/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: what the methods of `SvelteMap` and
  `SvelteSet` return, `getOrInsert`, the set methods with an argument, and the values that a map or a
  set stores (sec-sveltemap-writing, sec-sveltemap-getorinsert, sec-svelteset-read-methods,
  sec-svelteset-writing, sec-reactive-builtins).

  A `World` has any number of objects: maps and sets of `svelte/reactivity` (the states of `Map.lean`
  and `SetReq.lean`), set-like objects of user code or of the host, ordinary objects and `$state`
  proxies. `call` calls one method on one object and gives the result, the new world and the
  dependencies that the call records in a reaction. A `Sys` adds reactions: a reaction calls a list of
  methods, on objects of the program or on results of its earlier calls, and runs again after a
  statement of the program that gave a new version to a source it read. The command
  `reactive-collections` runs `run`. See spec/93-annex-d-formal/10-stdlib.md
  (sec-annex-d-stdlib-pkg-collections).
-/
import SvelteStdlib.FullMapProofs
import SvelteStdlib.SetReq
import SvelteStdlib.Pkg20StdlibReactivity01

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03

/-! ### Values and objects -/

/-- An ECMAScript value; `ref i` is the object with the number `i`. Its equality is SameValueZero. -/
abbrev Val := Pkg20StdlibReactivity01.Val

/-- IsStrictlyEqual (ECMA-262): `nan` differs from itself. -/
abbrev Val.seq : Val → Val → Bool := Pkg20StdlibReactivity01.Val.seq

/-- The number that ToNumber and ToIntegerOrInfinity give for the property `size` of an argument
    (ECMA-262 GetSetRecord). -/
inductive Sz where
  | nan
  | fin (n : Int)
  | inf
deriving DecidableEq, Repr

/-- A Set Record (ECMA-262 GetSetRecord): `size`, the results of the method `has`, and the values that
    the iterator returned by `keys` gives, in order. An object of user code can give any
    combination of them. -/
structure SetRec where
  size : Sz
  has : Val → Bool
  keys : List Val

/-- The property sources of a `$state` proxy (sec-createstateproxy), created when a property is read. -/
structure Sigs where
  ks : List (String × Nat)
  heap : Heap Int

/-- The kind of an object: a `SvelteMap` (sec-sveltemap), a `SvelteSet` (sec-svelteset), a set-like
    object that is neither (a built-in `Set` or `Map`, an object with `size`, `has` and `keys`), an
    ordinary object, a `$state` proxy. -/
inductive Body where
  | map (m : SMap.St Val Val)
  | set (m : SSet.St Val)
  | alike (r : SetRec)
  | plain
  | state (s : Sigs)

/-- An object: its kind and its own data properties. -/
structure Obj where
  body : Body
  props : List (String × Val)

/-- The objects, by number. -/
abbrev World := List Obj

/-- The sources that an object owns. -/
def Body.heap : Body → Heap Int
  | .map m => m.heap
  | .set m => m.heap
  | .state s => s.heap
  | _ => Heap.empty 0

/-- The sources of the object `i`. -/
def heapAt (w : World) (i : Nat) : Heap Int :=
  match w[i]? with
  | some o => o.body.heap
  | none => Heap.empty 0

/-- A dependency (AddDependency, sec-adddependency): a source of the object `obj` and its version. -/
structure WDep where
  obj : Nat
  dep : Dep
deriving DecidableEq, Repr

/-- The dependencies on sources of the object `i`. -/
def tag (i : Nat) (D : List Dep) : List WDep := D.map (WDep.mk i)

/-- Every recorded version is current. -/
def WValid (w : World) (D : List WDep) : Prop := ∀ d ∈ D, (heapAt w d.obj).ver d.dep.src = d.dep.ver

/-- A recorded version has changed: a reaction with these dependencies runs again. -/
def WNotified (w : World) (D : List WDep) : Prop := ¬ WValid w D

/-- `WValid` as the check that the executable makes. -/
def validB (w : World) (D : List WDep) : Bool :=
  D.all fun d => decide ((heapAt w d.obj).ver d.dep.src = d.dep.ver)

/-! ### Results -/

inductive Err where
  | typeError
  | rangeError
deriving DecidableEq, Repr

/-- What a call gives: a value, the keys or the entries of an iterator drained at once, or an exception. -/
inductive Out where
  | val (v : Val)
  | keys (l : List Val)
  | entries (l : List (Val × Val))
  | throws (e : Err)
deriving DecidableEq, Repr

/-- The result of a call, the world after it, the dependencies that it records. -/
structure Ret where
  w : World
  out : Out
  deps : List WDep

/-- The result of a read of a map: undefined for an absent key. -/
def resOut : SMap.Res Val Val → Out
  | .opt o => .val (o.getD .undef)
  | .bool b => .val (.bool b)
  | .keys l => .keys l
  | .entries l => .entries l
  | .num n => .val (.num n)

/-- The result of a read of a set. -/
def resOutS : SMap.Res Val Unit → Out
  | .bool b => .val (.bool b)
  | .keys l => .keys l
  | .num n => .val (.num n)
  | _ => .val .undef

/-- A read of a set as the member of `SvelteSet.prototype` with that name (sec-svelteset-reading): all
    of `keys()`, `values()`, `entries()`, `forEach` and iteration read [[VersionSource]]. A set has no
    method `get`. -/
def setRead : SMap.Read Val → Option (SSet.Read Val)
  | .get _ => none
  | .has k => some (.has k)
  | .keys => some .values
  | .values => some .values
  | .size => some .size

/-! ### The argument of a set method (ECMA-262 GetSetRecord) -/

/-- A read of the object `j`: a reactive read if it is a map or a set of `svelte/reactivity`. -/
def readObj (w : World) (j : Nat) (r : SMap.Read Val) : Ret :=
  match w[j]? with
  | some ⟨.map m, p⟩ =>
    let x := SMap.read m r
    ⟨w.set j ⟨.map x.2.2, p⟩, resOut x.1, tag j x.2.1⟩
  | some ⟨.set m, p⟩ =>
    match setRead r with
    | some r =>
      let x := SSet.read m r
      ⟨w.set j ⟨.set x.2.2, p⟩, resOutS x.1, tag j x.2.1⟩
    | none => ⟨w, .throws .typeError, []⟩
  | _ => ⟨w, .throws .typeError, []⟩

/-- Get(obj, "size") and ToNumber: NaN for an object without the property. -/
def argSize (w : World) (j : Nat) : Sz × List WDep × World :=
  match w[j]? with
  | some ⟨.alike r, _⟩ => (r.size, [], w)
  | _ =>
    let x := readObj w j .size
    (match x.out with | .val (.num n) => .fin n | _ => .nan, x.deps, x.w)

/-- The call `other.has(k)`. -/
def argHas (w : World) (j : Nat) (k : Val) : Bool × List WDep × World :=
  match w[j]? with
  | some ⟨.alike r, _⟩ => (r.has k, [], w)
  | _ =>
    let x := readObj w j (.has k)
    (decide (x.out = .val (.bool true)), x.deps, x.w)

/-- The call `other.keys()`, and the values that its iterator gives. -/
def argKeys (w : World) (j : Nat) : List Val × List WDep × World :=
  match w[j]? with
  | some ⟨.alike r, _⟩ => (r.keys, [], w)
  | _ =>
    let x := readObj w j .keys
    (match x.out with | .keys l => l | _ => [], x.deps, x.w)

/-- The seven methods of `Set.prototype` with a set as the argument (sec-svelteset-read-methods). -/
inductive SetOp where
  | isDisjointFrom | isSubsetOf | isSupersetOf
  | difference | intersection | symmetricDifference | union
deriving DecidableEq, Repr

/-- The result of a built-in set method: a Boolean, or the elements of the new Set. -/
inductive BRes where
  | bool (b : Bool)
  | set (l : List Val)
deriving DecidableEq, Repr

/-- `n ≤ size`. -/
def Sz.ge : Sz → Nat → Bool
  | .nan, _ => false
  | .fin z, n => decide ((n : Int) ≤ z)
  | .inf, _ => true

/-- `size ≤ n`. -/
def Sz.le : Sz → Nat → Bool
  | .nan, _ => false
  | .fin z, n => decide (z ≤ (n : Int))
  | .inf, _ => false

/-- The steps of GetSetRecord that check the size: NaN is a TypeError, a negative number a RangeError. -/
def Sz.check : Sz → Option Err
  | .nan => some .typeError
  | .fin z => if z < 0 then some .rangeError else none
  | .inf => none

/-- The calls `other.has(e)` for the elements `l` in order, until one gives the Boolean `stop`. -/
def hasLoop (w : World) (j : Nat) (stop : Option Bool) : List Val → List (Val × Bool) × List WDep × World
  | [] => ([], [], w)
  | e :: l =>
    let x := argHas w j e
    if stop = some x.1 then ([(e, x.1)], x.2.1, x.2.2)
    else
      let y := hasLoop x.2.2 j stop l
      ((e, x.1) :: y.1, x.2.1 ++ y.2.1, y.2.2)

/-- Append a value to a List of elements unless it is there. -/
def push (r : List Val) (k : Val) : List Val := if k ∈ r then r else r ++ [k]

/-- One value of the iteration of `intersection` over `other.keys()`, for the receiver `O`. -/
def interStep (O r : List Val) (k : Val) : List Val := if k ∈ O then push r k else r

/-- One value of the iteration of `symmetricDifference` (ECMA-262): an element of the receiver is
    removed from the result, another value is appended to it. -/
def symmStep (O r : List Val) (k : Val) : List Val := if k ∈ O then r.filter (· ≠ k) else push r k

/-- The built-in method `op` of `Set.prototype` (ECMA-262) on a Set with the elements `O` and the
    argument `j`, with every read of the argument that it makes. When the receiver is not larger than
    the argument, the elements are looked up with `has`, otherwise the argument is iterated with `keys`. -/
def runOp (op : SetOp) (O : List Val) (w : World) (j : Nat) : Except Err BRes × List WDep × World :=
  let s := argSize w j
  match s.1.check with
  | some e => (.error e, s.2)
  | none =>
    let small := s.1.ge O.length
    let withKeys (f : List Val → BRes) : Except Err BRes × List WDep × World :=
      let k := argKeys s.2.2 j
      (.ok (f k.1), s.2.1 ++ k.2.1, k.2.2)
    let withHas (stop : Option Bool) (f : List (Val × Bool) → BRes) : Except Err BRes × List WDep × World :=
      let h := hasLoop s.2.2 j stop O
      (.ok (f h.1), s.2.1 ++ h.2.1, h.2.2)
    match op with
    | .union => withKeys fun ks => .set (ks.foldl push O)
    | .symmetricDifference => withKeys fun ks => .set (ks.foldl (symmStep O) O)
    | .intersection =>
      if small then withHas none fun h => .set ((h.filter (·.2)).map (·.1))
      else withKeys fun ks => .set (ks.foldl (interStep O) [])
    | .difference =>
      if small then withHas none fun h => .set ((h.filter (!·.2)).map (·.1))
      else withKeys fun ks => .set (ks.foldl (fun r k => r.filter (· ≠ k)) O)
    | .isSubsetOf =>
      if small then withHas (some false) fun h => .bool (h.all (·.2))
      else (.ok (.bool false), s.2)
    | .isSupersetOf =>
      if s.1.le O.length then withKeys fun ks => .bool (ks.all fun k => decide (k ∈ O))
      else (.ok (.bool false), s.2)
    | .isDisjointFrom =>
      if small then withHas (some true) fun h => .bool (h.all (!·.2))
      else withKeys fun ks => .bool (ks.all fun k => decide (k ∉ O))

/-! ### The methods -/

/-- A method call or a property access on an object. `read` is one of the reading methods; `bump`
    is the choice that sec-sveltemap-set leaves to the implementation; the callback of
    `getOrInsertComputed` is a function that touches no source; `getProp` and `setProp` are the
    property accesses `o.n` and `o.n = v`. -/
inductive Call where
  | read (r : SMap.Read Val)
  | set (k v : Val) (bump : Bool)
  | add (k : Val)
  | delete (k : Val)
  | clear
  | getOrInsert (k v : Val) (bump : Bool)
  | getOrInsertComputed (k : Val) (f : Val → Val) (bump : Bool)
  | setOp (op : SetOp) (arg : Val)
  | getProp (n : String)
  | setProp (n : String) (v : Val)

/-- A method of a `SvelteMap` (sec-sveltemap-reading, sec-sveltemap-writing). -/
def mapCall (w : World) (i : Nat) (m : SMap.St Val Val) (p : List (String × Val)) : Call → Ret
  | .read r => readObj w i r
  | .set k v b => ⟨w.set i ⟨.map (SMap.write Val.seq m (.set k v b)), p⟩, .val (.ref i), []⟩
  | .delete k =>
    ⟨w.set i ⟨.map (SMap.write Val.seq m (.delete k)), p⟩, .val (.bool (decide (k ∈ akeys m.data))), []⟩
  | .clear => ⟨w.set i ⟨.map (SMap.write Val.seq m .clear), p⟩, .val .undef, []⟩
  | .getOrInsert k v b =>
    let x := SMap.getOrInsert Val.seq m k v b
    ⟨w.set i ⟨.map x.2.2, p⟩, resOut x.1, tag i x.2.1⟩
  | .getOrInsertComputed k f b =>
    let x := (SMap.getOrInsertComputed Val.seq m k f b).1
    ⟨w.set i ⟨.map x.2.2, p⟩, resOut x.1, tag i x.2.1⟩
  | _ => ⟨w, .throws .typeError, []⟩

/-- A method of a `SvelteSet` (sec-svelteset-reading, sec-svelteset-read-methods, sec-svelteset-writing).
    `difference`, `intersection`, `symmetricDifference` and `union` construct a `SvelteSet` from the
    built-in result. -/
def setCall (w : World) (i : Nat) (m : SSet.St Val) (p : List (String × Val)) : Call → Ret
  | .read r => readObj w i r
  | .add k => ⟨w.set i ⟨.set (SSet.write m (.add k)), p⟩, .val (.ref i), []⟩
  | .delete k => ⟨w.set i ⟨.set (SSet.write m (.delete k)), p⟩, .val (.bool (decide (k ∈ SSet.elems m))), []⟩
  | .clear => ⟨w.set i ⟨.set (SSet.write m .clear), p⟩, .val .undef, []⟩
  | .setOp op a =>
    let x := SSet.read m .values
    let w1 := w.set i ⟨.set x.2.2, p⟩
    match a with
    | .ref j =>
      let r := runOp op (SSet.elems m) w1 j
      match r.1 with
      | .error e => ⟨r.2.2, .throws e, tag i x.2.1 ++ r.2.1⟩
      | .ok (.bool b) => ⟨r.2.2, .val (.bool b), tag i x.2.1 ++ r.2.1⟩
      | .ok (.set l) => ⟨r.2.2 ++ [⟨.set (SSet.create l), []⟩], .val (.ref r.2.2.length), tag i x.2.1 ++ r.2.1⟩
    | _ => ⟨w1, .throws .typeError, tag i x.2.1⟩
  | _ => ⟨w, .throws .typeError, []⟩

/-- The source of a property of a `$state` proxy, created if there is none. -/
def Sigs.source (s : Sigs) (n : String) : Nat × Sigs :=
  match alookup s.ks n with
  | some x => (x, s)
  | none => ((s.heap.alloc 0).2, ⟨s.ks ++ [(n, (s.heap.alloc 0).2)], (s.heap.alloc 0).1⟩)

/-- The value of a property, or undefined. -/
def propOf (p : List (String × Val)) (n : String) : Val := (alookup p n).getD .undef

/-- `o.n`: only a `$state` proxy has a source to read. -/
def getProp (w : World) (i : Nat) (o : Obj) (n : String) : Ret :=
  match o.body with
  | .state s =>
    let x := s.source n
    ⟨w.set i ⟨.state x.2, o.props⟩, .val (propOf o.props n), [⟨i, x.2.heap.dep x.1⟩]⟩
  | _ => ⟨w, .val (propOf o.props n), []⟩

/-- `o.n = v`: a `$state` proxy writes the source of the property unless the value is IsStrictlyEqual. -/
def setProp (w : World) (i : Nat) (o : Obj) (n : String) (v : Val) : Ret :=
  let p := aset o.props n v
  match o.body with
  | .state s =>
    match alookup s.ks n with
    | some x =>
      let h := if Val.seq (propOf o.props n) v then s.heap else incr s.heap x
      ⟨w.set i ⟨.state ⟨s.ks, h⟩, p⟩, .val v, []⟩
    | none => ⟨w.set i ⟨.state s, p⟩, .val v, []⟩
  | b => ⟨w.set i ⟨b, p⟩, .val v, []⟩

/-- A call on the object `i`; a method that the object does not have is a TypeError. -/
def call (w : World) (i : Nat) (c : Call) : Ret :=
  match w[i]? with
  | none => ⟨w, .throws .typeError, []⟩
  | some o =>
    match c with
    | .getProp n => getProp w i o n
    | .setProp n v => setProp w i o n v
    | c => match o.body with
      | .map m => mapCall w i m o.props c
      | .set m => setCall w i m o.props c
      | _ => ⟨w, .throws .typeError, []⟩

/-! ### Reactions and programs -/

/-- The object of a call: one of the program, or the result of an earlier call of the same list, so
    that `map.set(a, 1).set(b, 2)` and `map.get(k).n` are lists of two calls. -/
inductive Target where
  | obj (i : Nat)
  | res (n : Nat)
deriving DecidableEq, Repr

structure BCall where
  t : Target
  c : Call

/-- The state of the execution of a list of calls: the world, the results, the calls made and the
    dependencies recorded so far; `own` is the number of objects when the execution began, so that the
    objects from `own` on are those that it created itself. -/
structure Run where
  w : World
  outs : List Out
  trace : List (Nat × Call)
  deps : List WDep
  own : Nat

/-- A run records no dependency on a source that it owns (sec-reactivity-owned-sources): those of the
    objects that it created, the key sources included (CreateInstanceSource, sec-createinstancesource). -/
def tracked (own : Nat) (D : List WDep) : List WDep := D.filter fun d => decide (d.obj < own)

/-- The object that a target names. -/
def resolve (w : World) (outs : List Out) (t : Target) : Option Nat :=
  (match t with
    | .obj i => some i
    | .res n => match outs[n]? with
      | some (.val (.ref i)) => some i
      | _ => none).filter fun i => decide (i < w.length)

/-- One call of a list. A result that is no object has none of the methods. -/
def Run.step (ρ : Run) (b : BCall) : Run :=
  match resolve ρ.w ρ.outs b.t with
  | none => { ρ with outs := ρ.outs ++ [.throws .typeError] }
  | some i =>
    let r := call ρ.w i b.c
    ⟨r.w, ρ.outs ++ [r.out], ρ.trace ++ [(i, b.c)], ρ.deps ++ tracked ρ.own r.deps, ρ.own⟩

/-- A list of calls, each in a `try` statement. -/
def exec (w : World) (bs : List BCall) : Run := bs.foldl Run.step ⟨w, [], [], [], w.length⟩

/-- A reaction: what it calls, and the calls and the dependencies of its last run; the objects from the
    number `own` on did not exist when that run began. -/
structure Reaction where
  body : List BCall
  trace : List (Nat × Call)
  deps : List WDep
  own : Nat

/-- The run of a reaction. -/
def Reaction.of (body : List BCall) (ρ : Run) : Reaction := ⟨body, ρ.trace, ρ.deps, ρ.own⟩

/-- What a flush does (sec-flush): the reactions in order, from the number `n` on; one with a dependency
    whose version has changed runs again. Gives the numbers and the results of those that ran. -/
def pass (w : World) (n : Nat) : List Reaction → World × List Reaction × List (Nat × List Out)
  | [] => (w, [], [])
  | R :: Rs =>
    if validB w R.deps then
      let x := pass w (n + 1) Rs
      (x.1, R :: x.2.1, x.2.2)
    else
      let ρ := exec w R.body
      let x := pass ρ.w (n + 1) Rs
      (x.1, .of R.body ρ :: x.2.1, (n, ρ.outs) :: x.2.2)

/-- The construction of an object: `new SvelteMap(entries)`, `new SvelteSet(elements)`, a set-like
    object, an object literal, `$state` of an object literal. -/
inductive Init where
  | map (l : List (Val × Val))
  | set (l : List Val)
  | alike (r : SetRec)
  | plain (p : List (String × Val))
  | state (p : List (String × Val))

def Init.obj : Init → Obj
  | .map l => ⟨.map (SMap.create l), []⟩
  | .set l => ⟨.set (SSet.create l), []⟩
  | .alike r => ⟨.alike r, []⟩
  | .plain p => ⟨.plain, p⟩
  | .state p => ⟨.state ⟨[], Heap.empty 0⟩, p⟩

/-- A statement of a program: it creates an object, creates a reaction, or makes calls outside every
    reaction. A flush follows. -/
inductive Stmt where
  | new (init : Init)
  | react (body : List BCall)
  | act (body : List BCall)

structure Sys where
  w : World
  rs : List Reaction

/-- What a statement gives: the results of its calls (for `react`, of the first run) and the reactions
    that ran again. -/
structure Log where
  outs : List Out
  runs : List (Nat × List Out)

/-- The flush after a statement. -/
def Sys.flush (w : World) (rs : List Reaction) (outs : List Out) : Sys × Log :=
  let x := pass w 0 rs
  (⟨x.1, x.2.1⟩, ⟨outs, x.2.2⟩)

def Sys.step (s : Sys) : Stmt → Sys × Log
  | .new init => Sys.flush (s.w ++ [init.obj]) s.rs []
  | .react body =>
    let ρ := exec s.w body
    Sys.flush ρ.w (s.rs ++ [.of body ρ]) ρ.outs
  | .act body =>
    let ρ := exec s.w body
    Sys.flush ρ.w s.rs ρ.outs

/-- A program: the final state, and what each statement gives. -/
def run (s : Sys) : List Stmt → Sys × List Log
  | [] => (s, [])
  | c :: cs =>
    let x := s.step c
    let y := run x.1 cs
    (y.1, x.2 :: y.2)

/-- The state after a program that starts with no object and no reaction. -/
def after (cs : List Stmt) : Sys := (run ⟨[], []⟩ cs).1

/-- No reaction is left to run (the executable reports it). -/
def Sys.stable (s : Sys) : Bool := s.rs.all fun R => validB s.w R.deps

/-! ### The results of the built-in methods, without their steps -/

/-- The distinct values of a list, in order of first occurrence. -/
def nub : List Val → List Val
  | [] => []
  | k :: l => k :: (nub l).filter (· ≠ k)

/-- The Set Record of an object, if it has one: its number of elements and its elements or keys. -/
def recAt (w : World) (j : Nat) : Option SetRec :=
  match w[j]? with
  | some ⟨.alike r, _⟩ => some r
  | some ⟨.map m, _⟩ => some ⟨.fin m.data.length, fun k => decide (k ∈ akeys m.data), akeys m.data⟩
  | some ⟨.set m, _⟩ => some ⟨.fin m.data.length, fun k => decide (k ∈ SSet.elems m), SSet.elems m⟩
  | _ => none

/-- The result of the built-in method `op` for the elements `O` and the Set Record `r`: the filters
    that the steps of ECMA-262 compute (`runOp_native`). -/
def native (op : SetOp) (O : List Val) (r : SetRec) : Except Err BRes :=
  match r.size.check with
  | some e => .error e
  | none => .ok <| match op with
    | .union => .set (O ++ nub (r.keys.filter fun k => decide (k ∉ O)))
    | .symmetricDifference =>
      .set (O.filter (fun k => decide (k ∉ r.keys)) ++ nub (r.keys.filter fun k => decide (k ∉ O)))
    | .intersection =>
      .set (if r.size.ge O.length then O.filter r.has else nub (r.keys.filter fun k => decide (k ∈ O)))
    | .difference =>
      .set (if r.size.ge O.length then O.filter (fun k => !r.has k) else O.filter fun k => decide (k ∉ r.keys))
    | .isSubsetOf => .bool (r.size.ge O.length && O.all r.has)
    | .isSupersetOf => .bool (r.size.le O.length && r.keys.all fun k => decide (k ∈ O))
    | .isDisjointFrom =>
      .bool (if r.size.ge O.length then O.all (fun k => !r.has k) else r.keys.all fun k => decide (k ∉ O))

end Pkg20StdlibReactivity03
end SvelteStdlib
