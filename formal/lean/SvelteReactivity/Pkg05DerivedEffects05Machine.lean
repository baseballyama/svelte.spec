/-
  Annex D.1, package 05-derived-effects-05 (sec-derived-variables, sec-initializederiveddeclarator,
  sec-derived-fields): a machine of deriveds and effects whose functions are programs over a host state with
  mutable variables, one-shot iterators and a console, and whose deriveds are created at run time.

  The machine of `Pkg05DerivedEffects02Machine.lean` has a fixed function for every derived, and its objects
  cannot be enumerated or iterated. This machine keeps the store of `MachineDerived.lean` (`XM.DS`: values,
  versions, [[Deps]], the assigned-value mark), its records of reads (`XM.recordX`), its Set (`XM.setS`) and
  steps 3 and 4 of AssignDerived (`XM.assignStep`), and the modes of that machine (`Mode`), and adds
  * structured JavaScript values (`Val`) with an identity: arrays, objects whose properties are data, state
    variables, deriveds or ordinary variables, closures, and iterables;
  * a host state (`Host`): the variables of the program, the positions of the iterators, the console;
  * the creation of a derived (`mkDer`) as an operation of a program, which stores its function (`St.fn`).

  Clause references: sec-initializederiveddeclarator, sec-evaluatederived, sec-get, sec-adddependency,
  sec-isdirty, sec-updatederived, sec-executederived, sec-updatereaction, sec-commitdependencies,
  sec-setderivedvalue, sec-checkmutation, sec-assignderived, sec-internalset, sec-flushbatch.
-/
import SvelteReactivity.Pkg05DerivedEffects02Machine

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-- What a name of a scope is bound to: an ordinary variable (`cell`), a state variable (`src`) or a derived
  variable (`der`, sec-derived-variables). -/
inductive Ref where
  | cell (c : Nat)
  | src (i : Nat)
  | der (k : Nat)
  deriving DecidableEq, Repr

/-- A lexical environment: the names in scope, the innermost first. -/
abbrev Scope := List (String × Ref)

mutual
/-- A JavaScript value. Arrays, objects, closures and iterables carry an identity (`id`), which every
  evaluation of a literal takes anew. `clo` is an arrow function: the number of its code, the environment and
  the `this` that it captured. `iter` is an iterable whose iteration gives `items`; if `once` is true it is a
  one-shot iterator, such as a generator object, whose position is in the host state. `err` is an error
  object, by its class or its code. -/
inductive Val where
  | undef
  | null
  | nan
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | err (kind : String)
  | arr (id : Nat) (xs : Slots)
  | obj (id : Nat) (ps : Props)
  | clo (id fn : Nat) (env : Scope) (this : Val)
  | iter (id : Nat) (once : Bool) (name : String) (items : Slots)
/-- What a property or an element holds: a value, or the variable that its getter and setter use. A property of
  a state proxy and a `$state` field are `src`, a derived field is `der` (sec-derived-fields), and an
  ordinary field of an instance is `cell`. -/
inductive Slot where
  | data (v : Val)
  | src (i : Nat)
  | der (k : Nat)
  | cell (c : Nat)
/-- The elements of an array. -/
inductive Slots where
  | nil
  | cons (x : Slot) (xs : Slots)
/-- The properties of an object in order; `own` is true if the property is an own enumerable one, and false if
  it is inherited, not enumerable or private. -/
inductive Props where
  | nil
  | cons (key : String) (own : Bool) (x : Slot) (ps : Props)
end

deriving instance DecidableEq for Val, Slot, Slots, Props
deriving instance Repr for Val, Slot, Slots, Props

instance : Inhabited Val := ⟨.undef⟩

/-- A completion (ECMA-262): a value, or the value that was thrown. -/
abbrev Cmp := Except Val Val

/-- IsStrictlyEqual: `NaN` differs from itself; objects are equal if they are the same object. (In the model
  the same identity comes with the same content.) -/
def strictEq (a b : Val) : Bool := decide (a = b) && !decide (a = .nan)

theorem strictEq_eq {a b : Val} (h : strictEq a b = true) : a = b := by simp [strictEq] at h; exact h.1

/-- The state of the program outside the reactive graph, which no operation of the graph tracks:
  * `next`: the next identity;
  * `cells`: the values of the ordinary variables (`none`: not initialized), `ncell` of them;
  * `slive`, `dlive`: whether the binding of a state or derived variable is initialized;
  * `pos`: how many items were taken from a one-shot iterator; `opens`: how often an iterable was iterated;
  * `log`: the console. -/
structure Host where
  next : Nat := 0
  ncell : Nat := 0
  cells : Nat → Option Val := fun _ => none
  slive : Nat → Bool := fun _ => false
  dlive : Nat → Bool := fun _ => false
  pos : Nat → Nat := fun _ => 0
  opens : Nat → Nat := fun _ => 0
  log : List Val := []

/-- A program: it returns, throws, reads or replaces the host state, or performs an operation of the graph
  and continues with its completion:
  * `get tracked s`: Get(s) (sec-get), inside `untrack` if `tracked` is false;
  * `set i v`: an assignment to a state variable (sec-set);
  * `assign d v`: an assignment to a derived variable or field (sec-assignderived);
  * `mkSrc i v`: the creation of state variable `i`; `mkDer d l c`: CreateDerived for number `d`, with the
    function `c`; `l` says whether it can be assigned (a `let` variable or a field). -/
inductive Code where
  | ret (v : Val)
  | throw (x : Val)
  | peek (k : Host → Code)
  | poke (h : Host) (next : Code)
  | get (tracked : Bool) (s : Sig) (k : Cmp → Code)
  | set (i : Nat) (v : Val) (k : Cmp → Code)
  | assign (d : Nat) (v : Val) (k : Cmp → Code)
  | mkSrc (i : Nat) (v : Val) (k : Cmp → Code)
  | mkDer (d : Nat) (l : Bool) (c : Code) (k : Cmp → Code)

instance : Inhabited Code := ⟨.ret .undef⟩

/-- The program that completes as `r`. -/
def Code.done : Cmp → Code
  | .ok v => .ret v
  | .error x => .throw x

/-- Runs `c`, then `k` with its completion. -/
def Code.bind : Code → (Cmp → Code) → Code
  | .ret v, f => f (.ok v)
  | .throw x, f => f (.error x)
  | .peek k, f => .peek (fun h => (k h).bind f)
  | .poke h c, f => .poke h (c.bind f)
  | .get t s k, f => .get t s (fun r => (k r).bind f)
  | .set i v k, f => .set i v (fun r => (k r).bind f)
  | .assign d v k, f => .assign d v (fun r => (k r).bind f)
  | .mkSrc i v k, f => .mkSrc i v (fun r => (k r).bind f)
  | .mkDer d l c k, f => .mkDer d l c (fun r => (k r).bind f)

/-- The state of a program:
  * `d`: values, versions, [[Deps]], the assigned-value mark, the number of evaluations (`XM.DS`);
  * `fn`: the function [[Fn]] of each derived, `made`: whether it was created, `lets`: whether it can be
    assigned; `host`: the host state;
  * instrumentation: `rd d`, `asn d`: how often `d` was read and assigned; `bad`: whether the function of some
    derived read a derived whose number is not smaller (the numbering is not topological for this history: a
    cycle, or a wrong choice of numbers). -/
structure St where
  d : XM.DS Val Val Unit
  fn : Nat → Code
  made : Nat → Bool
  lets : Nat → Bool
  host : Host
  rd : Nat → Nat
  asn : Nat → Nat
  bad : Bool

/-- The outcome of a program: the state, its completion and its tracked reads ([[Reads]]). -/
structure Out where
  st : St
  res : Cmp
  acc : List (Dep Cmp)

/-- The initial state: nothing is declared. -/
def St.init : St :=
  ⟨XM.DS.init (fun _ => .undef), fun _ => .throw (.err "ReferenceError"), fun _ => false, fun _ => false, {},
   fun _ => 0, fun _ => 0, false⟩

/-- The parameters of the store: StrictEquals for state variables and for step 3 of AssignDerived. Its
  functions of deriveds are not used. -/
def store : XM.XGraph Val Val Unit :=
  { fn := fun _ => .ret .undef, srcEq := some (fun _ => strictEq), strictEq := strictEq, stale := (),
    isError := fun _ => false }

/-- AddDependency (sec-adddependency) of a tracked read of a running reaction. -/
def note (m : Mode) (tracked : Bool) (s : Sig) (st : St) (acc : List (Dep Cmp)) : List (Dep Cmp) :=
  if tracked && (m != .none) then XM.recordX acc s (st.d.curVer s) (st.d.cur s) else acc

/-- Get(s) (sec-get) by a running program: a derived is brought up to date by `up` (UpdateDerived), and its
  value is returned or its error thrown. A derived reads only deriveds with a smaller
  number (another read throws, as a read of the derived itself, and is noted in `bad`). -/
def readSig (up : Nat → St → St) (m : Mode) (tracked : Bool) (s : Sig) (st : St) (acc : List (Dep Cmp)) : Out :=
  match s with
  | .src i => ⟨st, st.d.cur (.src i), note m tracked (.src i) st acc⟩
  | .der j =>
    if m.below j then
      let st1 := up j { st with rd := fset st.rd j (st.rd j + 1) }
      ⟨st1, st1.d.cur (.der j), note m tracked (.der j) st1 acc⟩
    else ⟨{ st with bad := true }, .error (.err "derived_references_self"), acc⟩

/-- AssignDerived(d, v) (sec-assignderived): CheckMutation, then the derived is brought up to date (step 2), and
  steps 3 and 4 are `XM.assignStep`. A derived that is not a `let` variable or a field is not assigned. -/
def assignD (up : Nat → St → St) (m : Mode) (d : Nat) (v : Val) (st : St) (acc : List (Dep Cmp)) : Out :=
  if m.isDer then ⟨st, .error (.err "state_unsafe_mutation"), acc⟩
  else if !(st.lets d) then ⟨st, .error (.err "TypeError"), acc⟩
  else
    let st1 := up d { st with asn := fset st.asn d (st.asn d + 1) }
    ⟨{ st1 with d := XM.assignStep store st1.d d v }, .ok v, acc⟩

/-- The creation of a state variable (sec-createsource): its value, with a new version. -/
def newSrc (i : Nat) (v : Val) (st : St) : St :=
  { st with d := { st.d with sval := fset st.d.sval i v, sver := fset st.d.sver i (st.d.wv + 1), wv := st.d.wv + 1 } }

/-- CreateDerived (sec-initializederiveddeclarator, step 4.a): the function is stored, not called. -/
def newDer (d : Nat) (l : Bool) (c : Code) (st : St) : St :=
  { st with fn := fset st.fn d c, made := fset st.made d true, lets := fset st.lets d l }

/-- Runs a program with ActiveReaction `m`; `up` is UpdateDerived. In the function of a derived every write is
  rejected by CheckMutation, and the model creates no signals there. -/
def exec (up : Nat → St → St) (m : Mode) : Code → St → List (Dep Cmp) → Out
  | .ret v, st, acc => ⟨st, .ok v, acc⟩
  | .throw x, st, acc => ⟨st, .error x, acc⟩
  | .peek k, st, acc => exec up m (k st.host) st acc
  | .poke h c, st, acc => exec up m c { st with host := h } acc
  | .get t s k, st, acc => let o := readSig up m t s st acc; exec up m (k o.res) o.st o.acc
  | .set i v k, st, acc =>
    if m.isDer then exec up m (k (.error (.err "state_unsafe_mutation"))) st acc
    else exec up m (k (.ok v)) { st with d := XM.setS store i v st.d } acc
  | .assign d v k, st, acc => let o := assignD up m d v st acc; exec up m (k o.res) o.st o.acc
  | .mkSrc i v k, st, acc =>
    if m.isDer then exec up m (k (.error (.err "unsupported"))) st acc
    else exec up m (k (.ok .undef)) (newSrc i v st) acc
  | .mkDer d l c k, st, acc =>
    if m.isDer || st.made d || decide (0 < st.d.runs d) then exec up m (k (.error (.err "unsupported"))) st acc
    else exec up m (k (.ok .undef)) (newDer d l c st) acc

/-- Whether a new result of a derived is equal to its value (step 2 of sec-setderivedvalue). -/
def same : Option Cmp → Cmp → Bool
  | some (.ok w), .ok v => strictEq v w
  | _, _ => false

/-- CommitDependencies and SetDerivedValue (sec-commitdependencies, sec-setderivedvalue) after an evaluation of
  derived `k`. -/
def commit (k : Nat) (o : Out) : St :=
  let s := o.st.d
  let s1 := { s with deps := fset s.deps k o.acc, asg := fset s.asg k false, runs := fset s.runs k (s.runs k + 1) }
  { o.st with d := if same (s.dval k) o.res then s1
      else { s1 with dval := fset s.dval k (some o.res), dver := fset s.dver k (s.wv + 1), wv := s.wv + 1 } }

/-- A signal is brought up to date (step 4.b.i of sec-isdirty). -/
def bring (up : Nat → St → St) : Sig → St → St
  | .src _, st => st
  | .der j, st => up j st

/-- Step 4.b of IsDirty (sec-isdirty): the dependencies in order, stopping at the first whose version differs from
  the recorded one. -/
def checkDeps (up : Nat → St → St) : List (Dep Cmp) → St → Bool × St
  | [], st => (false, st)
  | e :: rest, st =>
    let st1 := bring up e.sig st
    if st1.d.curVer e.sig = e.ver then checkDeps up rest st1 else (true, st1)

/-- One step of UpdateDerived (sec-updatederived): IsDirty, then ExecuteDerived if it is true. -/
def updStep (up : Nat → St → St) (k : Nat) (st : St) : St :=
  let q := if (st.d.dval k).isNone then (true, st) else checkDeps up (st.d.deps k) st
  if q.1 then commit k (exec up (.derived k) (q.2.fn k) q.2 []) else q.2

/-- UpdateDerived (sec-updatederived), by recursion on the numbering of the deriveds. -/
def upd (k : Nat) (st : St) : St :=
  updStep (fun j st' => if _h : j < k then upd j st' else st') k st
termination_by k

theorem upd_eq (k : Nat) (st : St) : upd k st = updStep (fun j st' => if j < k then upd j st' else st') k st := by
  rw [upd]; rfl

/-! ### Effects and flushes -/

/-- A program with effects: the state, and for each effect its [[Deps]], whether it ran, and how often. -/
structure W where
  st : St
  edeps : Nat → List (Dep Cmp)
  eran : Nat → Bool
  eruns : Nat → Nat

/-- The initial state. -/
def W.init : W := ⟨St.init, fun _ => [], fun _ => false, fun _ => 0⟩

/-- RunEffect (sec-runeffect). -/
def runE (eff : Nat → Code) (e : Nat) (w : W) : W :=
  let o := exec upd .effect (eff e) w.st []
  { st := o.st, edeps := fset w.edeps e o.acc, eran := fset w.eran e true, eruns := fset w.eruns e (w.eruns e + 1) }

/-- The visit of effect `e` by a flush: it runs if it never ran or IsDirty (sec-isdirty) is true for it. -/
def visit (eff : Nat → Code) (w : W) (e : Nat) : W :=
  let q := if w.eran e then checkDeps upd (w.edeps e) w.st else (true, w.st)
  if q.1 then runE eff e { w with st := q.2 } else { w with st := q.2 }

/-- A flush (sec-flushbatch) of the effects `0 .. n - 1`: rounds, at most `r`, until one runs no effect. -/
def flush (eff : Nat → Code) (n : Nat) : Nat → W → W
  | 0, w => w
  | r + 1, w =>
    let w' := (List.range n).foldl (visit eff) w
    if (List.range n).all (fun e => w'.eruns e == w.eruns e) then w' else flush eff n r w'

/-- An operation of a history: code outside every reaction (the top level of a module, an event handler), or a
  flush. -/
inductive Op where
  | run (c : Code)
  | flush (n r : Nat)

/-- Performs an operation: the new state and its completion. -/
def Op.exec (eff : Nat → Code) (w : W) : Op → W × Cmp
  | .run c => let o := Pkg05DerivedEffects05.exec upd .none c w.st []; ({ w with st := o.st }, o.res)
  | .flush n r => (Pkg05DerivedEffects05.flush eff n r w, .ok .undef)

/-- Performs the operations of a history in order. -/
def runOps (eff : Nat → Code) (w : W) (ops : List Op) : W := ops.foldl (fun w o => (o.exec eff w).1) w

end SvelteReactivity.Pkg05DerivedEffects05
