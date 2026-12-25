/-
  Annex D.1, package 06-props-04 (sec-props-reading, sec-props-fallback, sec-bindable-rune-client): props
  objects, prop references and their initialization, on the machine of deriveds and effects of
  `Pkg05DerivedEffects02Machine.lean`.

  * `PropsObj`: the props object of a component element (sec-component-props-layers): static layers of
    values, getters and accessors, and spread layers; or a state proxy passed to `mount`. Its [[Get]]
    (`PropsObj.get`) is a program of the machine, so the signals that a getter of the parent reads are
    read by the reaction of the child that is running.
  * `Ref`: a prop reference (sec-initializeprop), with FallbackDerived and Local as deriveds of the
    machine. `Ref.value` is PropValue, `fallbackRead` is step 3 of FallbackValue, `fallbackFn` the function
    of FallbackDerived, `Ref.read` is ReadPropReference, and `initProp` is InitializeProp.
  * `PropDecl`, `readLocal`: the properties of the pattern of `$props()`, and the read of a local binding.
  * `HOp`: a history: the operations of the machine (event handlers, flushes) and initializations.

  Simplifications. FallbackDerived exists from the start of InitializeProp instead of its first use (a
  derived that nobody read is not observable, derived.lazy). A property that an object of a spread layer
  does not have is read as the value `u`, the UNINITIALIZED marker of a state proxy, which no program
  uses. A state proxy that is spread, or passed as the props object, is given by the source of each of its
  keys; the source of a key that it does not have holds `u` (the reference creates it at the first `in`,
  sec-stateproxyhas).

  Clause references: sec-props-rune-client, sec-propnameof, sec-initializeprop, sec-propvalue,
  sec-fallbackvalue, sec-readpropreference, sec-component-props-layers, sec-props-conventions.
-/
import SvelteReactivity.Pkg05DerivedEffects02Writes
import SvelteStatic.Pkg06Props03

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02
export SvelteReactivity.Pkg05DerivedEffects02 (St Graph W Op Run Out Mode Code Act Decl Ora Cmp Obj Inv WInv Later Grows
  Kept Reran Eq1 Eval Quiet Pre Post RecOK RecFresh UpOK Settled exec step upd flush visit round readSig readSt call commit declare
  disconnect checkDeps runE runOps updStep step_ok upd_eq upd_ok upd_fresh upd_cases init_inv fresh_frame
  exec_ok checkDeps_ok checkAll_ok call_ok commit_ok visit_ok visits_ok flush_ok op_ok runOps_ok read_ok memo no_eval Unchanged fresh_sig)
open SvelteStatic.Pkg06Props03 (PropKey propNameOf)

variable {P : Type}

/-! ### The props object -/

/-- A prop definition of a static layer (sec-component-props-layers): a value, a getter, or a getter with
  a setter (`bind:`, or an own accessor of an object passed to `mount`). -/
inductive Def (P : Type) where
  | val (v : JV P)
  | getter (c : Code P)
  | accessor (c : Code P) (set : JV P → Code P)

/-- The program that reads a definition (sec-component-props-layers). -/
def Def.read : Def P → Code P
  | .val v => .ret v
  | .getter c => c
  | .accessor c _ => c

/-- A layer of a props object (sec-component-props-layers). `look key` of a spread layer evaluates the
  spread expression and reads `key` of the object; its value is the marker if the object does not have
  `key`. -/
inductive Layer (P : Type) where
  | static (ds : List (String × Def P))
  | spread (look : String → Code P)

/-- A props object: the layers of a component element, or a state proxy whose property `key` has the
  source `cell key` (`mount(C, { props: $state({ ... }) })`, sec-props-conventions). -/
inductive PropsObj (P : Type) where
  | layers (ls : List (Layer P))
  | proxy (cell : String → Nat)

/-- The tracked read of a signal, as a program (sec-get). -/
def getC (s : Sig) : Code P := .act (.get true s) Code.done

/-- The spread of a state proxy `{...obj}`: `key in obj` and `obj[key]` read the source of `key`
  (sec-stateproxyhas, sec-stateproxyget). -/
def lookCells (cell : String → Nat) (key : String) : Code P := getC (.src (cell key))

/-- The spread of an object that is not reactive, with the properties `ps`. -/
def lookPlain (u : P) (ps : List (String × JV P)) (key : String) : Code P :=
  .ret ((ps.lookup key).getD (.prim u))

/-- The spread of the object that the `$state.raw` variable of source `s` holds; `tbl` gives the properties of the
  objects that it may hold. -/
def lookRaw (u : P) (s : Nat) (tbl : JV P → List (String × JV P)) (key : String) : Code P :=
  (getC (.src s)).andThen (fun o => lookPlain u (tbl o) key)

/-- The definition of `key` in a static layer: the last one. -/
def lastDef (ds : List (String × Def P)) (key : String) : Option (Def P) := ds.reverse.lookup key

section
variable [DecidableEq P]

/-- [[Get]] of the layers, from the last one (`ls` is in reverse order). -/
def getL (u : P) (key : String) : List (Layer P) → Code P
  | [] => .ret .undef
  | .static ds :: ls =>
    match lastDef ds key with
    | some d => d.read
    | none => getL u key ls
  | .spread look :: ls => (look key).andThen (fun v => if v = .prim u then getL u key ls else .ret v)

/-- [[Get]](key) of the props object (sec-component-props-layers, sec-stateproxyget). -/
def PropsObj.get (u : P) (O : PropsObj P) (key : String) : Code P :=
  match O with
  | .layers ls => getL u key ls.reverse
  | .proxy cell => (getC (.src (cell key))).andThen (fun v => .ret (if v = .prim u then .undef else v))

/-- The answer of IsBoundProp, or the exception of an evaluation, with the state after it. -/
abbrev BoundOut (P : Type) := Except (JV P) Bool × St P × Run P

/-- Whether [[GetOwnProperty]](key) of the layers (from the last one) is an accessor with a setter: the
  layers are searched as by [[Get]]. -/
def boundL (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (key : String) :
    List (Layer P) → St P → Run P → BoundOut P
  | [], st, r => (.ok false, st, r)
  | .static ds :: ls, st, r =>
    match lastDef ds key with
    | some (.accessor _ _) => (.ok true, st, r)
    | some _ => (.ok false, st, r)
    | none => boundL N up m u key ls st r
  | .spread look :: ls, st, r =>
    let o := exec N up m (look key) st r
    match o.res with
    | .error x => (.error x, o.st, o.run)
    | .ok v => if v = .prim u then boundL N up m u key ls o.st o.run else (.ok false, o.st, o.run)

/-- IsBoundProp(P, key) (sec-props-conventions): an own accessor with a setter, or a key that the state
  proxy has. -/
def isBound (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (O : PropsObj P) (key : String) (st : St P)
    (r : Run P) : BoundOut P :=
  match O with
  | .layers ls => boundL N up m u key ls.reverse st r
  | .proxy cell =>
    let o := exec N up m (getC (.src (cell key))) st r
    (o.res.map (fun v => !(decide (v = .prim u))), o.st, o.run)

/-! ### Prop references -/

/-- A prop reference (sec-initializeprop): [[Props]], [[Key]], [[Fallback]], [[Bindable]], and the numbers of the
  deriveds [[FallbackDerived]] and [[Local]] (`none`: ~empty~). -/
structure Ref (P : Type) where
  props : PropsObj P
  key : String
  fallback : Option (Code P)
  bindable : Bool
  fd : Nat
  loc : Option Nat

/-- Step 3 of FallbackValue (sec-fallbackvalue): Get of FallbackDerived. -/
def fallbackRead (R : Ref P) : Code P := getC (.der R.fd)

/-- MaybeProxy(v) (sec-propvalue): CreateStateProxy(v). -/
def maybeProxy (v : JV P) : Code P := .act (.state v) Code.done

/-- The function of FallbackDerived (step 2 of sec-fallbackvalue) for the fallback expression `c`. -/
def fallbackFn (bindable : Bool) (c : Code P) : Code P := if bindable then c.andThen maybeProxy else c

/-- What PropValue does with the value of the props object (steps 2 to 4 of sec-propvalue). -/
def Ref.orFallback (R : Ref P) (v : JV P) : Code P :=
  if v = .undef then (if R.fallback.isSome then fallbackRead R else .ret .undef) else .ret v

/-- [[Get]] of the props object for the key of the reference (step 1 of sec-propvalue). -/
def Ref.get (u : P) (R : Ref P) : Code P := R.props.get u R.key

/-- PropValue(ref) (sec-propvalue). -/
def Ref.value (u : P) (R : Ref P) : Code P := (R.get u).andThen R.orFallback

/-- ReadPropReference(ref) (sec-readpropreference). -/
def Ref.read (u : P) (R : Ref P) : Code P :=
  match R.loc with
  | none => R.value u
  | some d => getC (.der d)

/-- The deriveds of the reference are those that the operations create: FallbackDerived evaluates the
  fallback expression, with MaybeProxy for a bindable prop (step 2 of sec-fallbackvalue), and Local performs
  PropValue (step 7 of sec-initializeprop). -/
structure Created (g : Graph P) (u : P) (R : Ref P) : Prop where
  fd : ∀ c, R.fallback = some c → g.decl R.fd = .expr (fallbackFn R.bindable c)
  loc : ∀ d, R.loc = some d → R.fd < d ∧ g.decl d = .expr (R.value u)

/-- The result of InitializeProp: whether [[Setter]] is not ~empty~, whether [[Local]] was created, and the
  completion with the state. -/
structure Init (P : Type) where
  setter : Bool
  isLocal : Bool
  out : Out P

/-- The declaration of a derived as a change of the state. -/
def makeD (d : Nat) (st : St P) : St P := (declare d st).1

/-- Step 7 of InitializeProp. -/
def makeLocal (R : Ref P) (b : Bool) (st : St P) : St P :=
  match R.loc with
  | some d => if b then makeD d st else st
  | none => st

/-- Steps 3 to 8 of InitializeProp (sec-initializeprop), after IsBoundProp gave `setter`. -/
def initRest (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (R : Ref P) (written setter : Bool) (st : St P)
    (r : Run P) : Init P :=
  let o := exec N up m (R.get u) st r
  let fin : Out P → Init P := fun o => ⟨setter, written && !setter, { o with st := makeLocal R (written && !setter) o.st, res := .ok .undef }⟩
  match o.res with
  | .error _ => ⟨setter, false, o⟩
  | .ok v =>
    if v = .undef ∧ R.fallback.isSome = true then
      let o' := exec N up m (fallbackRead R) o.st o.run
      match o'.res with
      | .error _ => ⟨setter, false, o'⟩
      | .ok _ => if setter then ⟨setter, false, throwErr "props_invalid_value" o'.st o'.run⟩ else fin o'
    else fin o

/-- Step 2 of InitializeProp: IsBoundProp for a bindable prop, and false for another one. -/
def boundOf (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (R : Ref P) (st : St P) (r : Run P) : BoundOut P :=
  if R.bindable then isBound N up m u R.props R.key st r else (.ok false, st, r)

/-- InitializeProp(P, key, fallback, bindable, written) (sec-initializeprop) for the reference `R`, whose
  [[Local]] is used if the prop is written and has no setter. -/
def initProp (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (R : Ref P) (written : Bool) (st : St P) (r : Run P) :
    Init P :=
  let b := boundOf N up m u R (makeD R.fd st) r
  match b.1 with
  | .error x => ⟨false, false, ⟨b.2.1, .error x, b.2.2⟩⟩
  | .ok s => initRest N up m u R written s b.2.1 b.2.2

/-- The reference that InitializeProp leaves: step 7 creates [[Local]] only for a written prop without a setter. -/
def Ref.after (R : Ref P) (i : Init P) : Ref P := { R with loc := if i.isLocal then R.loc else none }

/-! ### The pattern -/

/-- A property of the pattern of a props declaration (sec-props-rune-syntax): its key, its local binding, its
  fallback, whether it is `$bindable`, and the numbers of its deriveds. -/
structure PropDecl (P : Type) where
  key : PropKey
  name : String
  fallback : Option (Code P)
  bindable : Bool
  fd : Nat
  loc : Option Nat

/-- The prop reference of a property (sec-props-rune-client): its [[Key]] is PropNameOf of the key. -/
def PropDecl.ref (O : PropsObj P) (d : PropDecl P) : Ref P :=
  ⟨O, propNameOf d.key, d.fallback, d.bindable, d.fd, d.loc⟩

/-- The read of the local binding `l` (sec-props-rune-client): ReadPropReference of the property that binds
  it, if the pattern has one. -/
def readLocal (u : P) (O : PropsObj P) (pat : List (PropDecl P)) (l : String) : Option (Code P) :=
  (pat.find? (fun d => d.name == l)).map (fun d => (d.ref O).read u)

/-! ### Histories -/

/-- An operation of a history: one of the machine, or the evaluation of a property of a props declaration, by
  the instance script of the child. -/
inductive HOp (P : Type) where
  | op (o : Op P)
  | init (R : Ref P) (written : Bool)

/-- Performs an operation. -/
def HOp.run (g : Graph P) (u : P) (w : W P) : HOp P → W P
  | .op o => (o.run g w).1
  | .init R written => { w with st := (initProp g.N (upd g) .effect u R written w.st {}).out.st }

/-- Performs the operations of a history in order. -/
def runH (g : Graph P) (u : P) (w : W P) (hs : List (HOp P)) : W P := hs.foldl (fun w h => h.run g u w) w

/-- The state in which a history starts: the sources hold `vals`, and the deriveds of `D` are declared. -/
def start (vals : List (JV P)) (D : Nat → Bool) : W P :=
  { W.init vals with st := { St.init vals with made := D } }

end

end SvelteReactivity.Pkg06Props04
