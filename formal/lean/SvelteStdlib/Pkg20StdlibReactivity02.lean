/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the arguments of the constructors
  of `SvelteMap` and `SvelteSet` (sec-sveltemap-constructor, sec-svelteset-constructor).

  `Map.lean` and `SetReq.lean` start from a list of entries or elements. Here the constructors take
  any ECMAScript value, or no argument, and run the iteration protocol of ECMA-262 on it:
  GetIterator, IteratorStepValue, IteratorClose, the array pattern `[key, v]`, and Get of the
  properties "0" and "1" in the built-in `Map` constructor. What user code does in these steps
  is the parameter `Host S`: every step maps a state of the program (`S`, any type) to a new
  state and a result, so an iterable can be infinite, can be used up by the first iteration, can change
  other objects, and can throw at every step. The new instance is a state of `Map.lean`, so the
  theorems about reads and writes of the library apply to it (`SMap.Inv`).

  A constructor takes a number of iteration steps (`fuel`) and returns `none` when they do not suffice;
  the theorems hold for every number that suffices, and say which numbers do. An iteration that
  does not end has no result.

  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-constructors).
-/
import SvelteStdlib.SetReq

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02

/-! ### Values -/

/-- An ECMAScript value. `num` is a Number that is an integer, `negZero` is -0; `obj i` is the object
    number `i` of the program (functions included). Equality is SameValue; the keys of a map and the elements of a set
    are in the form `canon`, on which it is SameValueZero. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | negZero
  | nan
  | bigint (n : Int)
  | str (s : String)
  | sym (n : Nat)
  | obj (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- CanonicalizeKeyedCollectionKey (ECMA-262): -0 becomes +0. -/
def Val.canon : Val → Val
  | .negZero => .num 0
  | v => v

/-- ToBoolean (ECMA-262), used by step 9 of both constructors. -/
def Val.truthy : Val → Bool
  | .undef | .null | .negZero | .nan => false
  | .bool b => b
  | .num n => n != 0
  | .bigint n => n != 0
  | .str s => s != ""
  | .sym _ | .obj _ => true

/-- Whether the value is an Object. -/
def Val.isObject : Val → Bool
  | .obj _ => true
  | _ => false

/-- A thrown value: a TypeError of the language, or a value thrown by user code. -/
inductive Err where
  | typeError
  | thrown (v : Val)
deriving DecidableEq, Repr

/-- A property key. -/
inductive Key where
  | str (s : String)
  | sym (n : Nat)
deriving DecidableEq, Repr

/-! ### User code and the iteration protocol -/

/-- The result of GetIterator(v, sync): the value has no method `@@iterator` (it is not iterable); an
    exception (of user code, or of the language when the method is not callable or returns no
    Object); an iterator. -/
inductive GetIter where
  | notIterable
  | throws (e : Err)
  | iter (it : Nat)
deriving DecidableEq, Repr

/-- The result of IteratorStepValue. -/
inductive Step where
  | done
  | value (v : Val)
  | throws (e : Err)
deriving DecidableEq, Repr

/-- What user code and the objects of the program do, as functions of the state of the program: the
    operations of ECMA-262 that the constructors perform on values that they do not know. `close` is
    IteratorClose with a normal completion; with a throw completion its exception is ignored.
    `get`, `ownKeys` and `enumerable` are called on Objects only; `toStr` is ToString. -/
structure Host (S : Type) where
  getIter : S → Val → S × GetIter
  next : S → Nat → S × Step
  close : S → Nat → S × Option Err
  get : S → Val → Key → S × Except Err Val
  toStr : S → Val → S × Except Err String
  ownKeys : S → Val → S × Except Err (List Key)
  enumerable : S → Val → Key → S × Except Err Bool

variable {S α β γ : Type}

/-- GetIterator: a value that is not iterable is a TypeError. -/
def getIterator (H : Host S) (s : S) (v : Val) : S × Except Err Nat :=
  match H.getIter s v with
  | (s, .notIterable) => (s, .error .typeError)
  | (s, .throws e) => (s, .error e)
  | (s, .iter it) => (s, .ok it)

/-- The iteration of an iterator: `read` handles a value (in the state of the program), `add` adds what
    it gives to the accumulator, `onErr` is what happens to the iterator when `read` throws. -/
def loop (H : Host S) (read : S → Val → Option (S × Except Err α)) (onErr : S → Nat → S) (add : γ → α → γ) :
    Nat → S → Nat → γ → Option (S × Except Err γ)
  | 0, _, _, _ => none
  | fuel + 1, s, it, acc =>
    match H.next s it with
    | (s, .done) => some (s, .ok acc)
    | (s, .throws e) => some (s, .error e)
    | (s, .value v) =>
      match read s v with
      | none => none
      | some (s, .error e) => some (onErr s it, .error e)
      | some (s, .ok a) => loop H read onErr add fuel s it (add acc a)

/-- IteratorClose(iterator, throw completion): the exception of `return` is ignored. -/
def closeErr (H : Host S) (s : S) (it : Nat) : S := (H.close s it).1

/-- The binding of the array pattern `[key, v]` to an element (step 9.a.i of
    sec-sveltemap-constructor; ECMA-262 BindingInitialization of an ArrayBindingPattern): the first
    two values of its iteration, `undefined` for a missing one; the iterator is closed unless it
    ended or threw. -/
def destructure (H : Host S) (s : S) (e : Val) : S × Except Err (Val × Val) :=
  match getIterator H s e with
  | (s, .error x) => (s, .error x)
  | (s, .ok it) =>
    match H.next s it with
    | (s, .throws x) => (s, .error x)
    | (s, .done) => (s, .ok (.undef, .undef))
    | (s, .value a) =>
      match H.next s it with
      | (s, .throws x) => (s, .error x)
      | (s, .done) => (s, .ok (a, .undef))
      | (s, .value b) =>
        match H.close s it with
        | (s, some x) => (s, .error x)
        | (s, none) => (s, .ok (a, b))

/-- How the built-in constructor `Map` reads an element (ECMA-262 AddEntriesFromIterable): a TypeError
    when it is not an Object, otherwise its properties "0" and "1". -/
def entryOf (H : Host S) (s : S) (e : Val) : S × Except Err (Val × Val) :=
  if e.isObject then
    match H.get s e (.str "0") with
    | (s, .error x) => (s, .error x)
    | (s, .ok k) =>
      match H.get s e (.str "1") with
      | (s, .error x) => (s, .error x)
      | (s, .ok v) => (s, .ok (k, v))
  else (s, .error .typeError)

/-- The element of a set (step 9.a of sec-svelteset-constructor; ECMA-262 Set): the value itself. -/
def element (_ : Host S) (s : S) (e : Val) : S × Except Err (Val × Unit) := (s, .ok (e, ()))

/-- `Map.prototype.set` and `Set.prototype.add` of the built-in on [[MapData]] and [[SetData]] (a set is
    a map to `undefined`, `SetReq.lean`). -/
def addEntry (d : List (Val × β)) (p : Val × β) : List (Val × β) := aset d p.1.canon p.2

/-- How a constructor reads an element. -/
abbrev Reader (S β : Type) := S → Val → S × Except Err (Val × β)

/-- The iteration of `v` that adds the entries to an empty list. -/
def collect (H : Host S) (read : Reader S β) (fuel : Nat) (s : S) (v : Val) :
    Option (S × Except Err (List (Val × β))) :=
  match getIterator H s v with
  | (s, .error e) => some (s, .error e)
  | (s, .ok it) => loop H (fun s v => some (read s v)) (closeErr H) addEntry fuel s it []

/-- The built-in constructors `Map` and `Set` (ECMA-262): nothing is added for `undefined` and `null`;
    otherwise the argument is iterated. The result is [[MapData]] or [[SetData]]. -/
def native (H : Host S) (read : Reader S β) (fuel : Nat) (s : S) (arg : Option Val) :
    Option (S × Except Err (List (Val × β))) :=
  match arg.getD .undef with
  | .undef | .null => some (s, .ok [])
  | v => collect H read fuel s v

/-! ### The constructors -/

/-- The client variant in development and in production mode, and the server variant
    (sec-stdlib-reactivity-variants). -/
inductive Mode where
  | dev
  | prod
  | server
deriving DecidableEq, Repr

/-- A new instance: a built-in object with its data (the server variant), or an instance of the
    client class with its sources (`SMap.St`). -/
inductive Made (β : Type) where
  | builtin (data : List (Val × β))
  | client (m : SMap.St Val β)

/-- A client instance whose [[MapData]] is `data`, with [[SizeSource]] holding the number of entries and
    without key sources (steps 4 to 6 and 9.b). -/
def ofData (data : List (Val × β)) : SMap.St Val β :=
  let (h1, verS) := (Heap.empty (0 : Int)).alloc 0
  let (h2, sizeS) := h1.alloc data.length
  { data, ks := [], verS, sizeS, heap := h2 }

/-- `new SvelteMap(iterable)` and `new SvelteSet(iterable)` (sec-sveltemap-constructor,
    sec-svelteset-constructor), with the readers of the built-in class (`rn`) and of step 9.a (`rc`).
    Server: the built-in constructor. Development: step 8 replaces the argument with a new built-in
    object, whose exception propagates; it is truthy, and its iteration gives its entries as new
    arrays, which step 9 adds (`SMap.create`). Production: step 9 alone. -/
def construct (H : Host S) (rn rc : Reader S β) (m : Mode) (fuel : Nat) (s : S) (arg : Option Val) :
    Option (S × Except Err (Made β)) :=
  match m with
  | .server => (native H rn fuel s arg).map fun r => (r.1, r.2.map .builtin)
  | .dev => (native H rn fuel s arg).map fun r => (r.1, r.2.map fun d => .client (SMap.create d))
  | .prod =>
    let v := arg.getD .undef
    if v.truthy then (collect H rc fuel s v).map fun r => (r.1, r.2.map fun d => .client (ofData d))
    else some (s, .ok (.client (ofData [])))

/-- `new Map(iterable)`. -/
def nativeMap (H : Host S) := native H (entryOf H)
/-- `new Set(iterable)`. -/
def nativeSet (H : Host S) := native H (element H)
/-- `new SvelteMap(iterable)` (sec-sveltemap-constructor). -/
def newMap (H : Host S) (m : Mode) (fuel : Nat) (s : S) (arg : Option Val) := construct H (entryOf H) (destructure H) m fuel s arg
/-- `new SvelteSet(iterable)` (sec-svelteset-constructor). -/
def newSet (H : Host S) (m : Mode) (fuel : Nat) (s : S) (arg : Option Val) := construct H (element H) (element H) m fuel s arg

/-- A read of the new instance: that of the built-in class, or that of the client class. -/
def Made.read : Made β → SMap.Read Val → SMap.Res Val β
  | .builtin d, r => SMap.builtin r d
  | .client m, r => (SMap.read m r).1

/-! ### What the requirements speak about -/

/-- The distinct values of a list, in order of first occurrence. -/
def firstOcc : List Val → List Val
  | [] => []
  | k :: l => k :: (firstOcc l).filter (· ≠ k)

/-- The value of the last entry with the key `k`. -/
def lastVal : List (Val × β) → Val → Option β
  | [], _ => none
  | p :: l, k => match lastVal l k with
    | some v => some v
    | none => if p.1.canon = k then some p.2 else none

/-- The entries of the map that is made from the entries `L`: the distinct keys (SameValueZero) in
    order of first occurrence, each with the last value given for it. -/
def contents (L : List (Val × β)) : List (Val × β) :=
  (firstOcc (L.map (·.1.canon))).filterMap fun k => (lastVal L k).map (k, ·)

/-- A part of an iteration: from the state `s` on, the iterator gives values that are read as `l`, one
    after the other, which leads to the state `s'`. -/
inductive Items (H : Host S) (read : S → Val → Option (S × Except Err α)) (it : Nat) : S → List α → S → Prop where
  | nil (s : S) : Items H read it s [] s
  | cons {s s1 s2 s3 : S} {v : Val} {a : α} {l : List α} (hn : H.next s it = (s1, .value v))
      (hr : read s1 v = some (s2, .ok a)) (ht : Items H read it s2 l s3) : Items H read it s (a :: l) s3

/-- The iteration of `v`, started in the state `s`, gives exactly `l` and ends in the state `s'`. -/
def Iterates (H : Host S) (read : S → Val → Option (S × Except Err α)) (s : S) (v : Val) (l : List α) (s' : S) : Prop :=
  ∃ s1 it s2, H.getIter s v = (s1, .iter it) ∧ Items H read it s1 l s2 ∧ H.next s2 it = (s', .done)

/-- The iteration of `v` fails with `e`: no iterator, an exception of the iterator, or an element whose
    reader throws, after which the iterator is closed. -/
def Fails (H : Host S) (read : Reader S β) (s : S) (v : Val) (e : Err) (s' : S) : Prop :=
  getIterator H s v = (s', .error e) ∨
  ∃ s1 it l s2, H.getIter s v = (s1, .iter it) ∧ Items H (fun s v => some (read s v)) it s1 l s2 ∧
    (H.next s2 it = (s', .throws e) ∨
     ∃ s3 x s4, H.next s2 it = (s3, .value x) ∧ read s3 x = (s4, .error e) ∧ s' = closeErr H s4 it)

/-- Whether an argument is not iterated at all: a falsy one in production mode, `undefined` (or no
    argument) and `null` otherwise. -/
def Skipped (m : Mode) (arg : Option Val) : Prop :=
  match m with
  | .prod => (arg.getD .undef).truthy = false
  | _ => arg.getD .undef = .undef ∨ arg.getD .undef = .null

instance (m : Mode) (arg : Option Val) : Decidable (Skipped m arg) := by
  unfold Skipped; cases m <;> infer_instance

/-- The reader of a mode: that of the built-in class, except in production mode. -/
def readerOf (rn rc : Reader S β) : Mode → Reader S β
  | .prod => rc
  | _ => rn

/-- The entries `L` that a constructor takes from its argument, and the state after it. -/
def Gives (H : Host S) (rn rc : Reader S β) (m : Mode) (s : S) (arg : Option Val) (L : List (Val × β)) (s' : S) : Prop :=
  if Skipped m arg then L = [] ∧ s' = s
  else Iterates H (fun s v => some (readerOf rn rc m s v)) s (arg.getD .undef) L s'

/-- The entries that `new SvelteMap(arg)` takes from its argument (lib.reactivity.map.constructor): the
    properties "0" and "1" of the elements, as for `new Map(arg)`; in production mode the first two
    values of the iteration of the elements. For arrays both are the same (`map_of_arrays`). -/
def MapGives (H : Host S) := Gives H (entryOf H) (destructure H)
/-- The elements that `new SvelteSet(arg)` takes from its argument (lib.reactivity.set.constructor). -/
def SetGives (H : Host S) := Gives H (element H) (element H)

/-- The new instance with the entries `L`. -/
def build (m : Mode) (L : List (Val × β)) : Made β :=
  match m with
  | .server => .builtin (contents L)
  | _ => .client (ofData (contents L))

end Pkg20StdlibReactivity02
end SvelteStdlib
