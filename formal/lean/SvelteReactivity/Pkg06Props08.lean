/-
  Annex D.1, package 06-props-08 (sec-inspect-rune-client): `$inspect` and the programs that change
  what it inspects.

  * **InspectSnapshot** (`cloneC`, `snapC`, sec-evaluateinspect): Clone without its `toJSON` step.
    The copies are the nodes of a separate list while the copy is made, and become new objects of the
    memory at the end (`commit`), so what is a copy and what is an original is visible in the types.
  * **One run of the eager effect** (`inspRun`, steps 3.a to 3.f of sec-evaluateinspect) with the
    calls that it makes: every evaluation of the inspected expressions, of the callback expression,
    and every call of the callback with its arguments is an event (`Ev`).
  * **The system** (`W`): the memory and the values of the sources, the `$inspect` effects, user
    effects, and the trace of events. An operation (`opStep`) that changes a signal marks the eager
    effects that depend on it and runs them before it returns (step 1.b of sec-markreactions), unless
    a mutating Array method is running (`Code.defer`), which runs them when it returns or throws.
  * **Programs** (`Code`, `runCode`): the same program may be an event handler, the body of a user
    effect, or a function that an Array method calls.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-snapshot-clone, sec-set,
  sec-markreactions, sec-reactivity-effect-kinds, sec-checkmutation, sec-untrack, sec-stateproxyset,
  sec-stateproxydelete.
-/
import SvelteReactivity.StateIntEager
import SvelteReactivity.Rows46Array

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### InspectSnapshot -/

/-- A value of a copy (sec-snapshot-clone): a value that Clone returns as it is (a primitive,
  `undefined`, an EventTarget, or an object that StructuredClone cannot copy), or the copy number `j`. -/
inductive CV (P : Type) where
  | val (x : XJ P)
  | node (j : Nat)
  deriving DecidableEq, Repr

/-- A copy that Clone makes (sec-snapshot-clone): an array or plain object (steps 1.d, 1.e), a new
  `Map` or `Set` with the entries of `v` (1.b, 1.c), a new `Date` (1.f), or the structured clone of the
  object `a` (step 3). -/
inductive Node (P : Type) where
  | ord (arr : Bool) (props : List (PKey × CV P)) (len : Nat)
  | mapOf (v : XJ P)
  | setOf (v : XJ P)
  | dateOf (a : Nat)
  | inst (a : Nat)
  deriving DecidableEq, Repr

/-- What Clone threads through: the Map `cloned`, and the copies made so far (sec-snapshot-clone). -/
abbrev CS (P : Type) := List (XJ P × CV P) × List (Node P)

/-- The entry of `cloned` for a value (step 1.a of sec-snapshot-clone). -/
def seen : List (XJ P × CV P) → XJ P → Option (CV P)
  | [], _ => none
  | (a, c) :: l, v => if a = v then some c else seen l v

/-- The step of Clone that applies to an object that is not in `cloned` (sec-snapshot-clone, steps
  1.b to 1.f, 2 and 3, 4; without step 1.g, the `toJSON` step, inspect.snapshot.no-tojson). -/
inductive Cls where
  | map | set | array | plain | date
  | inst (a : Nat)
  | keep
  deriving DecidableEq, Repr

/-- The step of Clone for the object `v`: see `Cls` (sec-snapshot-clone, sec-evaluateinspect). IsArray of
  a proxy is that of its target (`vKind`). A number `ho i` that no object has does not occur in a
  program; it counts as an empty object. -/
def cls (E : Env P) (h : H P) (v : XJ P) : Cls :=
  match vKind E h v with
  | some .map => .map
  | some .set => .set
  | some .array => .array
  | some .plain => .plain
  | some .date => .date
  | _ => match v with
    | .ext a => if isEventTarget E h v then .keep else if E.T.clone a then .inst a else .keep
    | .ho _ => .plain
    | _ => .keep

/-- Step 1.d.iii of Clone for a list of indices: a present index is copied, a hole stays a hole
  (sec-snapshot-clone). `rc` is Clone. -/
def cloneIdxC (E : Env P) (rc : XJ P → CS P → M P (CV P × CS P)) (v : XJ P) :
    List Nat → CS P → M P (List (PKey × CV P) × CS P)
  | [], st => M.pure ([], st)
  | n :: ns, st => M.bind (vHas E v (.idx n)) (fun b =>
      if b then M.bind (vGet E v (.idx n)) (fun x => M.bind (rc x st) (fun r =>
        M.bind (cloneIdxC E rc v ns r.2) (fun q => M.pure ((.idx n, r.1) :: q.1, q.2))))
      else cloneIdxC E rc v ns st)

/-- Step 1.e.iii of Clone for a list of keys (sec-snapshot-clone). -/
def cloneKeysC (E : Env P) (rc : XJ P → CS P → M P (CV P × CS P)) (v : XJ P) :
    List PKey → CS P → M P (List (PKey × CV P) × CS P)
  | [], st => M.pure ([], st)
  | k :: ks, st => M.bind (vGet E v k) (fun x => M.bind (rc x st) (fun r =>
      M.bind (cloneKeysC E rc v ks r.2) (fun q => M.pure ((k, r.1) :: q.1, q.2))))

/-- The integer value of a `length` (step 1.d of sec-snapshot-clone). -/
def lenJ (E : Env P) : XJ P → Nat
  | .prim q => E.O.toU32 q
  | _ => 0

/-- Reads the signals of the list with Get (sec-get). -/
def readAll : List Nat → M P Unit
  | [] => M.pure ()
  | s :: l => M.bind (M.getS s) (fun _ => readAll l)

/-- Clone(value, cloned, ...) without its `toJSON` step, as InspectSnapshot uses it
  (sec-snapshot-clone, sec-evaluateinspect). `fuel` is the depth of the call stack: a deeper value
  throws a RangeError, like any function that calls itself too often. `it` gives the signals that the
  iteration over a Map or Set reads (steps 1.b and 1.c) or that the time value of a Date reads (step 1.f),
  given the objects of the memory: none for an ordinary one, those of its contents for a reactive one
  such as a `SvelteMap` or a `SvelteDate`. -/
def cloneC (E : Env P) (it : List (HObj P) → XJ P → List Nat) : Nat → XJ P → CS P → M P (CV P × CS P)
  | 0, _, _ => M.throw .rangeError
  | fuel + 1, v, st => fun h =>
    match v with
    | .undef => M.pure (.val v, st) h
    | .prim _ => M.pure (.val v, st) h
    | _ =>
      match seen st.1 v with
      | some c => M.pure (c, st) h
      | none =>
        let new : Node P → M P (CV P × CS P) := fun n => M.pure (.node st.2.length, (st.1, st.2 ++ [n]))
        match cls E h v with
        | .map => M.bind (readAll (it h.objs v)) (fun _ => new (.mapOf v)) h
        | .set => M.bind (readAll (it h.objs v)) (fun _ => new (.setOf v)) h
        | .array => M.bind (vGet E v PKey.length) (fun l =>
            M.bind (cloneIdxC E (cloneC E it fuel) v (List.range (lenJ E l))
                ((v, .node st.2.length) :: st.1, st.2 ++ [.ord true [] (lenJ E l)]))
              (fun q => M.pure (.node st.2.length, (q.2.1, lset q.2.2 st.2.length (.ord true q.1 (lenJ E l)))))) h
        | .plain => M.bind (vKeys E v) (fun ks =>
            M.bind (cloneKeysC E (cloneC E it fuel) v ks
                ((v, .node st.2.length) :: st.1, st.2 ++ [.ord false [] 0]))
              (fun q => M.pure (.node st.2.length, (q.2.1, lset q.2.2 st.2.length (.ord false q.1 0))))) h
        | .date => M.bind (readAll (it h.objs v)) (fun _ => new (.dateOf (dateAddr h v))) h
        | .inst a => new (.inst a) h
        | .keep => M.pure (.val v, st) h

/-- The elements of the Array of step 3.c of sec-evaluateinspect, copied in order with one Map. -/
def cloneL (E : Env P) (it : List (HObj P) → XJ P → List Nat) (fuel : Nat) : List (XJ P) → CS P → M P (List (CV P) × CS P)
  | [], st => M.pure ([], st)
  | v :: vs, st => M.bind (cloneC E it fuel v st) (fun r =>
      M.bind (cloneL E it fuel vs r.2) (fun q => M.pure (r.1 :: q.1, q.2)))

/-- The value of the program that a value of a copy is (sec-snapshot-clone), when the copies are the
  objects from `base` on; `at_ a j` is the address of the structured clone of `a` that is the object
  `j` (an oracle of HTML StructuredClone, which returns a new object each time). -/
def CV.out (at_ : Nat → Nat → Nat) (base : Nat) (ns : List (Node P)) : CV P → XJ P
  | .val x => x
  | .node j => match ns[j]? with
    | some (.inst a) => .ext (at_ a (base + j))
    | _ => .ho (base + j)

/-- The object of the memory that a copy is (sec-snapshot-clone). A structured clone is described by
  the oracle of objects; its place in the list of objects is not used. -/
def Node.out (at_ : Nat → Nat → Nat) (base : Nat) (ns : List (Node P)) : Node P → HObj P
  | .ord arr props len => .ord arr (props.map (fun q => (q.1, q.2.out at_ base ns))) len
  | .mapOf v => .mapOf v
  | .setOf v => .setOf v
  | .dateOf a => .dateOf a
  | .inst _ => .ord false [] 0

/-- The memory with the copies `ns` as new objects (sec-snapshot-clone). -/
def commit (at_ : Nat → Nat → Nat) (ns : List (Node P)) (h : H P) : H P :=
  { h with objs := h.objs ++ ns.map (Node.out at_ h.objs.length ns) }

/-- The context of the programs: the environment, the addresses of structured clones, the depth of the
  call stack, and the signals that the iteration over a Map or Set, or the time value of a Date, reads
  (sec-snapshot-clone). -/
structure Ctx (P : Type) where
  E : Env P
  at_ : Nat → Nat → Nat
  fuel : Nat
  iter : List (HObj P) → XJ P → List Nat := fun _ _ => []

/-- InspectSnapshot(list) (sec-evaluateinspect): the copies of the values, with one Map for all. -/
def snapC (C : Ctx P) (vals : List (XJ P)) : M P (List (XJ P)) :=
  M.bind (cloneL C.E C.iter C.fuel vals ([], [])) (fun q => fun h =>
    .ret (.ok (q.1.map (CV.out C.at_ h.objs.length q.2.2)) (commit C.at_ q.2.2 h)))

/-- `[[Set]]` of an ordinary object or array that the program or Clone created (ECMA-262 10.1.9), for
  the callback that changes what it receives (inspect.snapshot). -/
def putOrd (o : XJ P) (k : PKey) (v : XJ P) : M P Unit := fun h =>
  match o with
  | .ho j => match h.objs[j]? with
    | some (.ord arr props len) =>
      let props' := if props.any (fun q => q.1 = k) then props.map (fun q => if q.1 = k then (k, v) else q) else props ++ [(k, v)]
      let len' := match k with | .idx n => if arr then max len (n + 1) else len | _ => len
      .ret (.ok () { h with objs := lset h.objs j (.ord arr props' len') })
    | _ => .ret (.ok () h)
  | _ => .ret (.ok () h)

/-! ### One run of the eager effect -/

/-- What an observer sees (sec-inspect-rune-client): the inspected expressions of the `$inspect`
  number `i` are evaluated; its callback expression is evaluated; its callback (the function `f`) is
  called with `args`, in the memory `h`; the program prints `vs`; the user effect `e` runs. -/
inductive Ev (P : Type) where
  | thunk (i : Nat)
  | cbExpr (i : Nat)
  | call (i f : Nat) (args : List (XJ P)) (h : H P)
  | say (vs : List (XJ P)) (h : H P)
  | effect (e : Nat)

/-- [[Equals]] of the sources (sec-createsource). -/
abbrev eqs (E : Env P) : Nat → SV P → SV P → Bool := fun _ => svEq E.O

/-- The result of one run of the function `fn` of the eager effect (step 3 of sec-evaluateinspect):
  the exception that it throws, if any; what an observer saw; the memory and the values of the
  sources; the sources read with Get; and whether step 3.e was reached. -/
structure Run (P : Type) where
  exc : Option Err
  evs : List (Ev P)
  h : H P
  val : Nat → SV P
  deps : List Nat
  done : Bool

/-- The type that the callback receives (InvokeInspector, sec-evaluateinspect). -/
def typeOf (I : Inspect P) (initial : Bool) : XJ P := .prim (if initial then I.tInit else I.tUpdate)

/-- Steps 3.a to 3.f of sec-evaluateinspect, from the memory `h` and the values `σ`: the inspected
  expressions (an exception ends the run normally, inspect.exception); InspectSnapshot; and, inside
  Untrack, the callback expression and the call of its value with the type and the copies
  (inspect.with.callback-evaluation), or of the inspector with the copies. -/
def inspRun (C : Ctx P) (i : Nat) (I : Inspect P) (initial : Bool) (h : H P) (σ : Nat → SV P) : Run P :=
  let a := (I.thunk h).exec (eqs C.E) σ
  match a.1 with
  | .err _ h1 => ⟨none, [.thunk i], h1, a.2.2, Prg.Act.tracked a.2.1, false⟩
  | .ok vals h1 =>
    let b := (snapC C vals h1).exec (eqs C.E) a.2.2
    let d1 := Prg.Act.tracked a.2.1 ++ Prg.Act.tracked b.2.1
    match b.1 with
    | .err e h2 => ⟨some e, [.thunk i], h2, b.2.2, d1, false⟩
    | .ok cs h2 =>
      if I.withType then
        let c := (untrack (C.E.fns I.inspector .undef []) h2).exec (eqs C.E) b.2.2
        let d2 := d1 ++ Prg.Act.tracked c.2.1
        match c.1 with
        | .err e h3 => ⟨some e, [.thunk i, .cbExpr i], h3, c.2.2, d2, false⟩
        | .ok fv h3 =>
          match I.fnOf fv with
          | none => ⟨some .typeError, [.thunk i, .cbExpr i], h3, c.2.2, d2, false⟩
          | some f =>
            let args := typeOf I initial :: cs
            let d := (untrack (C.E.fns f .undef args) h3).exec (eqs C.E) c.2.2
            match d.1 with
            | .err e h4 => ⟨some e, [.thunk i, .cbExpr i, .call i f args h3], h4, d.2.2, d2 ++ Prg.Act.tracked d.2.1, false⟩
            | .ok _ h4 => ⟨none, [.thunk i, .cbExpr i, .call i f args h3], h4, d.2.2, d2 ++ Prg.Act.tracked d.2.1, true⟩
      else
        let d := (untrack (C.E.fns I.inspector .undef cs) h2).exec (eqs C.E) b.2.2
        match d.1 with
        | .err e h4 => ⟨some e, [.thunk i, .call i I.inspector cs h2], h4, d.2.2, d1 ++ Prg.Act.tracked d.2.1, false⟩
        | .ok _ h4 => ⟨none, [.thunk i, .call i I.inspector cs h2], h4, d.2.2, d1 ++ Prg.Act.tracked d.2.1, true⟩

/-! ### The system -/

/-- What a reaction records (sec-commitdependencies): its dependencies, the values that the signals
  had, and whether a source that it depends on has changed since ([[Status]] dirty). -/
structure Rec (P : Type) where
  deps : List Nat
  seen : Nat → SV P
  stale : Bool

/-- An `$inspect` effect (sec-evaluateinspect): its closure, `initial` of step 2, and its record. -/
structure Insp (P : Type) where
  I : Inspect P
  initial : Bool
  rcd : Rec P

/-- A user effect (sec-reactivity-effect-kinds) with the function number `body`, and its record. -/
structure Eff (P : Type) where
  body : Nat
  rcd : Rec P

/-- A derived (sec-derived), whose value is a function of the values of the sources. It has the
  number `src` among the sources; its value is brought up to date after every operation, which cannot
  be told apart from an evaluation on demand, because the function has no side effect. -/
structure Der (P : Type) where
  src : Nat
  fn : (Nat → SV P) → SV P

/-- The state of the system (sec-reactivity-agent-state): the memory, the values of the sources, the
  deriveds, the `$inspect` effects and the user effects in the order of their creation, whether a
  mutating Array method is running (inspect.array-method), the number of runs of reactions, the
  reads of the running user effect, and the trace of events. -/
structure W (P : Type) where
  h : H P
  σ : Nat → SV P
  ders : List (Der P)
  insps : List (Insp P)
  effs : List (Eff P)
  deferred : Bool
  runs : Nat
  reads : List Nat
  trace : List (Ev P)

/-- The value of the signal `s` (sec-get). -/
def W.cur (w : W P) (s : Nat) : SV P := M.resolve w.h s (w.σ s)

/-- Whether the signal `s` is a derived (sec-derived). -/
def W.isDer (w : W P) (s : Nat) : Bool := w.ders.any (fun d => d.src == s)

/-- IsDirty(reaction) (sec-isdirty): a source that it depends on has changed, or a derived that it
  depends on, brought up to date, has another value than the reaction saw. -/
def needs (E : Env P) (w : W P) (r : Rec P) : Bool :=
  r.stale || r.deps.any (fun s => w.isDer s && !(svEq E.O (w.cur s) (r.seen s)))

/-- The memory at the start of a run of a reaction of kind `k` (sec-updatereaction). -/
def W.enter (w : W P) (k : RK) : H P :=
  { w.h with rx := some k, run := w.runs + 1, untrack := false, owned := [] }

/-- The memory `h` after a nested run, with the reaction that was running in `h0` running again
  (sec-updatereaction). -/
def back (h0 h : H P) : H P :=
  { h with rx := h0.rx, run := h0.run, untrack := h0.untrack, owned := h0.owned }

/-- RunEffect of the `$inspect` effect number `i` (sec-runeffect, sec-evaluateinspect). -/
def runInsp (C : Ctx P) (i : Nat) (x : Insp P) (w : W P) : Option Err × W P :=
  let r := inspRun C i x.I x.initial (w.enter .eager) w.σ
  (r.exc, { w with
    h := back w.h r.h
    σ := r.val
    runs := w.runs + 1
    insps := lset w.insps i ⟨x.I, x.initial && !r.done, ⟨r.deps, fun s => M.resolve r.h s (r.val s), false⟩⟩
    trace := w.trace ++ r.evs })

/-- Runs those of the given eager effects that are dirty, in order (sec-reactivity-effect-kinds). An
  exception stops the loop and propagates out of the write (inspect.unsafe-mutation). -/
def runDirty (C : Ctx P) : List Nat → W P → Option Err × W P
  | [], w => (none, w)
  | i :: is, w =>
    match w.insps[i]? with
    | none => runDirty C is w
    | some x =>
      if needs C.E w x.rcd then
        match runInsp C i x w with
        | (some e, w') => (some e, w')
        | (none, w') => runDirty C is w'
      else runDirty C is w

/-- The eager effects run, unless a mutating Array method is running (inspect.array-method). -/
def settle (C : Ctx P) (w : W P) : Option Err × W P :=
  if w.deferred then (none, w) else runDirty C (List.range w.insps.length) w

/-- The sources that a run of a program changes, in order (step 1 of sec-internalset). -/
def changes {S α : Type} (eq : Nat → S → S → Bool) (σ : Nat → S) : Prg S α → List Nat
  | .ret _ => []
  | .get s k => changes eq σ (k (σ s))
  | .peek s k => changes eq σ (k (σ s))
  | .set s v k => if eq s v (σ s) = true then changes eq σ k else s :: changes eq (fset σ s v) k

/-- MarkReactions for the changed sources `ch` (sec-markreactions): a reaction that depends on one of
  them is dirty. -/
def Rec.mark (ch : List Nat) (r : Rec P) : Rec P :=
  { r with stale := r.stale || r.deps.any (fun s => decide (s ∈ ch)) }

/-- The deriveds brought up to date, in the order of their creation (sec-derived). -/
def derive (E : Env P) (ds : List (Der P)) (h : H P) (σ : Nat → SV P) : Nat → SV P :=
  ds.foldl (fun σ d =>
    let v := d.fn (fun s => M.resolve h s (σ s))
    if svEq E.O v (M.resolve h d.src (σ d.src)) then σ else fset σ d.src v) σ

/-- The result of an operation, without its memory (sec-reactivity-error-operations). -/
def Res.out {α : Type} : Res P α → Except Err α
  | .ok a _ => .ok a
  | .err e _ => .error e

/-- The state after the operation `m` alone: its writes are made and the reactions marked, and no
  eager effect has run (sec-set, sec-markreactions). -/
def after {α : Type} (E : Env P) (m : M P α) (w : W P) : W P :=
  let r := (m w.h).exec (eqs E) w.σ
  let ch := changes (eqs E) w.σ (m w.h)
  { w with
    h := r.1.mem
    σ := derive E w.ders r.1.mem r.2.2
    insps := w.insps.map (fun x => { x with rcd := x.rcd.mark ch })
    effs := w.effs.map (fun x => { x with rcd := x.rcd.mark ch })
    reads := w.reads ++ Prg.Act.tracked r.2.1 }

/-- An operation of a program (sec-set): `m`, and, if it changed a source, the eager effects before it
  returns. In a program every operation outside an Array method contains one Set at most, as its last
  step, so the eager effects run as part of each Set. -/
def opStep {α : Type} (C : Ctx P) (m : M P α) (w : W P) : Except Err α × W P :=
  let q := Res.out ((m w.h).exec (eqs C.E) w.σ).1
  if changes (eqs C.E) w.σ (m w.h) = [] then (q, after C.E m w)
  else match settle C (after C.E m w) with
    | (none, w') => (q, w')
    | (some e, w') => (.error e, w')

/-- Evaluates `$inspect(...)` or `$inspect(...).with(...)` (sec-evaluateinspect) in an active effect:
  a new eager effect, run at once. The value is undefined. -/
def evalInspect (C : Ctx P) (I : Inspect P) (w : W P) : Except Err (XJ P) × W P :=
  let x : Insp P := ⟨I, true, ⟨[], w.cur, true⟩⟩
  match runInsp C w.insps.length x { w with insps := w.insps ++ [x] } with
  | (none, w') => (.ok .undef, w')
  | (some e, w') => (.error e, w')

/-! ### Programs -/

/-- Programs (sec-inspect-rune-client): the end, with a value or an exception; an operation; printing;
  `$inspect`; a call of a mutating Array method on a state proxy, whose steps are `body`, among them
  the functions that the method calls (inspect.array-method); `$derived`; `$effect` with the function
  number `b`; `flushSync()`. The rest of the program receives the result, so it can catch an
  exception. -/
inductive Code (P : Type) : Type 1 where
  | done (r : Except Err (XJ P))
  | op {α : Type} (m : M P α) (k : Except Err α → Code P)
  | say (vs : List (XJ P)) (k : Code P)
  | inspect (I : Inspect P) (k : Except Err (XJ P) → Code P)
  | defer (body : Code P) (k : Except Err (XJ P) → Code P)
  | derived (f : (Nat → SV P) → SV P) (k : Nat → Code P)
  | effect (b : Nat) (k : Code P)
  | flush (k : Code P)

/-- The end of a mutating Array method (inspect.array-method): the outermost one runs the eager
  effects that are dirty, whether it returned (`r`) or threw. -/
def endMethod {α : Type} (C : Ctx P) (d : Bool) (r : Except Err α) (w : W P) : Except Err α × W P :=
  match settle C { w with deferred := d } with
  | (none, w') => (r, w')
  | (some e, w') => (.error e, w')

/-- Runs a program (sec-inspect-rune-client); `fl` is what `flushSync()` does. -/
def runCode (C : Ctx P) (fl : W P → Option Err × W P) : Code P → W P → Except Err (XJ P) × W P
  | .done r, w => (r, w)
  | .op m k, w => runCode C fl (k (opStep C m w).1) (opStep C m w).2
  | .say vs k, w => runCode C fl k { w with trace := w.trace ++ [.say vs w.h] }
  | .inspect I k, w => runCode C fl (k (evalInspect C I w).1) (evalInspect C I w).2
  | .defer body k, w =>
    let q := runCode C fl body { w with deferred := true }
    let z := endMethod C w.deferred q.1 q.2
    runCode C fl (k z.1) z.2
  | .derived f k, w =>
    runCode C fl (k w.h.nsrc) { w with
      h := { w.h with nsrc := w.h.nsrc + 1, inits := w.h.inits ++ [(w.h.nsrc, f w.cur)] }
      ders := w.ders ++ [⟨w.h.nsrc, f⟩] }
  | .effect b k, w => runCode C fl k { w with effs := w.effs ++ [⟨b, ⟨[], w.cur, true⟩⟩] }
  | .flush k, w =>
    match fl w with
    | (none, w') => runCode C fl k w'
    | (some e, w') => (.error e, w')

/-- RunEffect of the user effect number `e` (sec-runeffect), whose function `run` executes. -/
def runEffect (run : W P → Except Err (XJ P) × W P) (e : Nat) (x : Eff P) (w : W P) : Option Err × W P :=
  let q := run { w with h := w.enter .effect, runs := w.runs + 1, reads := [], trace := w.trace ++ [.effect e]
                        effs := lset w.effs e ⟨x.body, ⟨[], w.cur, false⟩⟩ }
  (match q.1 with | .ok _ => none | .error e => some e,
    { q.2 with h := back w.h q.2.h, reads := w.reads, effs := lset q.2.effs e ⟨x.body, ⟨q.2.reads, q.2.cur, false⟩⟩ })

/-- One pass over the user effects (sec-runusereffects): those that are dirty run, in order. -/
def runEffects (E : Env P) (run : Nat → W P → Except Err (XJ P) × W P) : List Nat → W P → Option Err × W P
  | [], w => (none, w)
  | e :: es, w =>
    match w.effs[e]? with
    | none => runEffects E run es w
    | some x =>
      if needs E w x.rcd then
        match runEffect (run x.body) e x w with
        | (some er, w') => (some er, w')
        | (none, w') => runEffects E run es w'
      else runEffects E run es w

/-- Flush() (sec-flush): passes over the user effects until none is dirty, at most `n` times
  (batch.depth-exceeded). `B` gives the functions of the user effects. -/
def flushN (C : Ctx P) (B : Nat → Code P) : Nat → W P → Option Err × W P
  | 0, w => (some (.rt "effect_update_depth_exceeded"), w)
  | n + 1, w =>
    if w.effs.any (fun x => needs C.E w x.rcd) then
      match runEffects C.E (fun b w => runCode C (flushN C B n) (B b) w) (List.range w.effs.length) w with
      | (some e, w') => (some e, w')
      | (none, w') => flushN C B n w'
    else (none, w)

/-! ### Assignments as programs -/

/-- `x = v` for a state variable (sec-state-variables). -/
def assignVar (E : Env P) (s : Nat) (raw : Bool) (v : XJ P) (k : Except Err Unit → Code P) : Code P :=
  .op (setVar E s raw v) k

/-- The record of a proxy at the current time (sec-state-proxy-records). -/
def withRec {α : Type} (i : Nat) (d : α) (f : PR P → M P α) : M P α := fun h =>
  match prxAt h i with
  | some r => f r h
  | none => M.pure d h

/-- Continues after an operation, or ends with its exception (sec-reactivity-error-operations). -/
def orThrow {α : Type} (k : Except Err Unit → Code P) (f : α → Code P) : Except Err α → Code P
  | .ok a => f a
  | .error e => k (.error e)

/-- Steps 8 to 11 of StateProxySet (sec-stateproxyset), one Set in each operation, and the check of the
  target that a Proxy object makes after the trap (state.proxy.set-non-writable). -/
def propTail (E : Env P) (i : Nat) (key : PKey) (v : XJ P) (has : Bool) (k : Except Err Unit → Code P) : Code P :=
  .op (withRec i () (fun r => fun h => (match tGop E h.objs r.target key with
      | some (.acc _ (some f) _ _) => M.bind (E.fns f (.prx i) [v]) (fun _ => M.pure ())
      | _ => M.pure ()) h)) (orThrow k (fun _ =>
    let fin : Code P := .op (withRec i () (fun r => fun h =>
      if E.inv.set (tGop E h.objs r.target key) v then M.pure () h else M.throw .typeError h)) k
    if has then fin
    else .op (withRec i () (fun r => extendLen E r key)) (orThrow k (fun _ =>
      .op (withRec i () (fun r => bumpVersion r)) (orThrow k (fun _ => fin))))))

/-- Steps 6 and 7 of StateProxySet (sec-stateproxyset): the Set of the source of the property. The
  result tells whether the property was present. -/
def propStore (E : Env P) (i : Nat) (key : PKey) (v : XJ P) (has0 : Bool) : M P Bool := withRec i true (fun r =>
  match srcOf r.sources key with
  | none => fun h =>
    if !has0 || tracked E h.objs r.target key then
      M.bind (createProp i key (.js .undef)) (fun s => M.bind (proxify E v) (fun pv =>
        M.bind (M.setS s (.js pv)) (fun _ => M.pure has0))) h
    else M.pure has0 h
  | some s => M.bind (M.peekS s) (fun old => M.bind (proxify E v) (fun pv =>
      M.bind (M.setS s (.js pv)) (fun _ => M.pure (decide (old ≠ .missing))))))

/-- The removal of the indices of a list, one Set in each operation (step 5.g of sec-stateproxyset);
  the continuation receives whether an element was removed. -/
def removeIdx (E : Env P) (i : Nat) (k : Except Err Unit → Code P) (f : Bool → Code P) : List Nat → Bool → Code P
  | [], b => f b
  | n :: ns, b => .op (truncOne E i n) (orThrow k (fun a => removeIdx E i k f ns (a || b)))

/-- `o[key] = v` for a state proxy (StateProxySet, sec-stateproxyset), as a program whose operations
  contain one Set at most, so that the eager effects run after each of them. -/
def assignProp (E : Env P) (i : Nat) (key : PKey) (v : XJ P) (k : Except Err Unit → Code P) : Code P :=
  .op (withRec i (false, none) (fun r => M.bind (checkMutation r.version) (fun _ => fun h =>
      let has0 := (tGop E h.objs r.target key).isSome || inhIgnored E h.objs r.target key
      if r.isArray = true ∧ key = PKey.length then
        M.bind (toLen E v) (fun n => M.bind (match srcOf r.sources PKey.length with
          | some ls => M.peekS ls
          | none => M.pure .missing) (fun l => M.pure (has0, some (n, lenOfSV E l)))) h
      else M.pure (has0, none) h))) (orThrow k (fun q =>
    match q.2 with
    | none => .op (propStore E i key v q.1) (orThrow k (fun has => propTail E i key v has k))
    | some (n, l) => removeIdx E i k (fun removed =>
        let rest := Code.op (propStore E i key (.prim (E.O.ofNat n)) q.1) (orThrow k (fun has => propTail E i key v has k))
        if removed then .op (withRec i () (fun r => bumpVersion r)) (orThrow k (fun _ => rest)) else rest)
        (List.range' n (l - n)) false))

/-- `delete o[key]` for a state proxy (StateProxyDelete, sec-stateproxydelete), one Set in each
  operation. -/
def deleteProp (E : Env P) (i : Nat) (key : PKey) (k : Except Err Unit → Code P) : Code P :=
  .op (withRec i false (fun r => M.bind (checkMutation r.version) (fun _ =>
      match srcOf r.sources key with
      | some s => M.bind (M.setS s .missing) (fun _ => M.pure true)
      | none => fun h => if tHas E h.objs r.target key then M.bind (createProp i key .missing) (fun _ => M.pure true) h
          else M.pure false h))) (orThrow k (fun b =>
    let fin : Code P := .op (withRec i () (fun r => fun h =>
      if E.inv.del (tExt E r.target) (tGop E h.objs r.target key) then M.pure () h else M.throw .typeError h)) k
    if b then .op (withRec i () (fun r => bumpVersion r)) (orThrow k (fun _ => fin)) else fin))

/-- A call of a mutating Array method (inspect.array-method) that performs the operations of `m`: Gets,
  Sets and the calls of the functions given to it. -/
def callMethod (m : M P (XJ P)) (k : Except Err (XJ P) → Code P) : Code P :=
  .defer (.op m .done) k

end SvelteReactivity.Pkg06Props08
