/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-01: objects, prototypes, internal
  slots and module exports of `svelte/reactivity` (sec-reactive-builtins,
  sec-reactive-builtins-brand, sec-stdlib-reactivity-variants, sec-svelteset-lazy-methods,
  sec-sveltedate-lazy-methods, sec-svelte-reactivity, sec-svelte-reactivity-window-exports,
  sec-svelte-store).

  The other modules of this library model the state of one instance. Here a program creates any
  number of maps, sets, dates, URLs and search params, built-in ones and those of the module
  `svelte/reactivity`, in the client or the server variant, and calls any method through the
  prototype chain (`o.get(k)`) or taken from a prototype with any object as the this value
  (`Map.prototype.get.call(o, k)`, `SvelteMap.prototype.get.call(o, k)`). An object has a
  prototype, the internal slot of its built-in class (its **contents**) and, in the client variant,
  the internal slots of the class of `svelte/reactivity`. The sources of a map or of a set are those
  of `Map.lean`, those of a date are those of `Date.lean`, and URLs and search params live in the
  heap of `ELIntURL.lean`.

  ECMA-262 (Map, Set, Set iterators, property lookup, instanceof) is transcribed; the
  host's `Date` and the URL Standard are oracles (`Host`), and so are the own properties of
  the built-in prototypes, which depend on the host (sec-sveltedate-reading,
  lib.reactivity.set.methods-installed). The command `reactive-objects` runs `run`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-objects).
-/
import SvelteStdlib.ExtServer
import SvelteStdlib.ELIntURL

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity01

open SSet.Ext (SD compact It)

/-! ### Values, property keys, classes -/

/-- An ECMAScript value of a program. `ref i` is the object that the program created as number `i`.
    Equality is SameValueZero (`nan` equals itself); -0 is not a value of the model. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | nan
  | str (s : String)
  | ref (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- IsStrictlyEqual (ECMA-262): `nan` differs from itself. -/
def Val.seq : Val → Val → Bool
  | .nan, _ => false
  | a, b => decide (a = b)

/-- A property key: a String, or one of three well-known symbols. -/
inductive PKey where
  | str (s : String)
  | iterator
  | toPrimitive
  | toStringTag
deriving DecidableEq, Repr

/-- The five built-in classes that `svelte/reactivity` extends (sec-reactive-builtins). -/
inductive Cls where
  | map | set | date | url | params
deriving DecidableEq, Repr

/-- The built-in class, or the class of `svelte/reactivity`. -/
inductive Side where
  | builtin
  | svelte
deriving DecidableEq, Repr

/-- sec-stdlib-reactivity-variants. -/
inductive Variant where
  | client
  | server
deriving DecidableEq, Repr

/-- The methods of a `SvelteMap` (sec-sveltemap-reading, sec-sveltemap-writing). -/
inductive MapM where
  | get | has | keys | values | entries | iterator | forEach | size | set | delete | clear
  | getOrInsert | getOrInsertComputed
deriving DecidableEq, Repr

def MapM.all : List MapM :=
  [.get, .has, .keys, .values, .entries, .iterator, .forEach, .size, .set, .delete, .clear,
   .getOrInsert, .getOrInsertComputed]

def MapM.key : MapM → PKey
  | .get => .str "get" | .has => .str "has" | .keys => .str "keys" | .values => .str "values"
  | .entries => .str "entries" | .iterator => .iterator | .forEach => .str "forEach"
  | .size => .str "size" | .set => .str "set" | .delete => .str "delete" | .clear => .str "clear"
  | .getOrInsert => .str "getOrInsert" | .getOrInsertComputed => .str "getOrInsertComputed"

/-- The methods of a `SvelteSet` (sec-svelteset-reading, sec-svelteset-writing). -/
inductive SetM where
  | has | keys | values | entries | iterator | size | add | delete | clear
  | forEach | isDisjointFrom | isSubsetOf | isSupersetOf
  | difference | intersection | symmetricDifference | union
deriving DecidableEq, Repr

/-- The methods in the class body of `SvelteSet`; the others are installed by the first construction
    (sec-svelteset-lazy-methods). -/
def SetM.body : List SetM := [.has, .keys, .values, .entries, .iterator, .size, .add, .delete, .clear]

/-- The two lists of sec-svelteset-read-methods, in order. -/
def SetM.lazy : List SetM :=
  [.forEach, .isDisjointFrom, .isSubsetOf, .isSupersetOf, .difference, .intersection,
   .symmetricDifference, .union]

def SetM.key : SetM → PKey
  | .has => .str "has" | .keys => .str "keys" | .values => .str "values" | .entries => .str "entries"
  | .iterator => .iterator | .size => .str "size" | .add => .str "add" | .delete => .str "delete"
  | .clear => .str "clear" | .forEach => .str "forEach" | .isDisjointFrom => .str "isDisjointFrom"
  | .isSubsetOf => .str "isSubsetOf" | .isSupersetOf => .str "isSupersetOf"
  | .difference => .str "difference" | .intersection => .str "intersection"
  | .symmetricDifference => .str "symmetricDifference" | .union => .str "union"

/-- The accessors and methods of a `SvelteURL` (sec-svelteurl-getters, sec-svelteurl-setters). -/
inductive UrlM where
  | comp (c : FullURL.Comp)
  | host | origin | href | searchParams | toString | toJSON
deriving DecidableEq, Repr

def UrlM.all : List UrlM :=
  FullURL.Comp.all.map .comp ++ [.host, .origin, .href, .searchParams, .toString, .toJSON]

def UrlM.key : UrlM → PKey
  | .comp .protocol => .str "protocol" | .comp .username => .str "username"
  | .comp .password => .str "password" | .comp .hostname => .str "hostname"
  | .comp .port => .str "port" | .comp .pathname => .str "pathname" | .comp .hash => .str "hash"
  | .comp .search => .str "search" | .host => .str "host" | .origin => .str "origin"
  | .href => .str "href" | .searchParams => .str "searchParams" | .toString => .str "toString"
  | .toJSON => .str "toJSON"

/-- The setter of an accessor of `SvelteURL.prototype`, if it has one (sec-svelteurl-setters). -/
def UrlM.setter : UrlM → Option FullURL.Setter
  | .comp c => some (.comp c)
  | .host => some .host
  | .href => some .href
  | _ => none

/-- The methods of a `SvelteURLSearchParams` (sec-svelteurlsearchparams-reading,
    sec-svelteurlsearchparams-writing). -/
inductive ParM where
  | get | getAll | has | keys | values | entries | iterator | forEach | toString | size
  | append | delete | set | sort
deriving DecidableEq, Repr

def ParM.all : List ParM :=
  [.get, .getAll, .has, .keys, .values, .entries, .iterator, .forEach, .toString, .size, .append,
   .delete, .set, .sort]

def ParM.key : ParM → PKey
  | .get => .str "get" | .getAll => .str "getAll" | .has => .str "has" | .keys => .str "keys"
  | .values => .str "values" | .entries => .str "entries" | .iterator => .iterator
  | .forEach => .str "forEach" | .toString => .str "toString" | .size => .str "size"
  | .append => .str "append" | .delete => .str "delete" | .set => .str "set" | .sort => .str "sort"

/-- The method of a list with this property key. -/
def ofKey {M : Type} (key : M → PKey) (l : List M) (k : PKey) : Option M := l.find? fun m => key m = k

def MapM.of (k : PKey) : Option MapM := ofKey MapM.key MapM.all k
def SetM.of (k : PKey) : Option SetM := ofKey SetM.key (SetM.body ++ SetM.lazy) k
def UrlM.of (k : PKey) : Option UrlM := ofKey UrlM.key UrlM.all k
def ParM.of (k : PKey) : Option ParM := ofKey ParM.key ParM.all k

/-- A reading method of `Date.prototype` (sec-sveltedate-reading): the name starts with "get" or "to",
    or is "valueOf". -/
def isReading (n : String) : Bool := n.startsWith "get" || n.startsWith "to" || n == "valueOf"

/-- A writing method of `Date.prototype` (sec-sveltedate-reading): the name starts with "set". -/
def isWriting (n : String) : Bool := n.startsWith "set"

/-! ### Functions and properties -/

/-- A function object. `host c k` is the function of the host whose initial name is `k` among those of
    the built-in class `c`, `hostSet c k` the setter of its accessor `k`; `ovr c k` and `ovrSet c k`
    are those that the class of `svelte/reactivity` defines; `ctor s c` is a constructor. -/
inductive Fn where
  | host (c : Cls) (k : PKey)
  | hostSet (c : Cls) (k : PKey)
  | ovr (c : Cls) (k : PKey)
  | ovrSet (c : Cls) (k : PKey)
  | ctor (s : Side) (c : Cls)
deriving DecidableEq, Repr

/-- An own property of a prototype object: a function, an accessor, or a String (`@@toStringTag`). -/
inductive Prp where
  | fn (f : Fn)
  | acc (get : Fn) (set : Option Fn)
  | tag (s : String)
deriving DecidableEq, Repr

/-- An own property of a built-in prototype on a host. `method n` is the function whose initial name
    is `n`, so that two properties can have the same function (`Set.prototype.keys` and
    `Set.prototype.values`; `toGMTString` and `toUTCString` of ECMA-262 Annex B). -/
inductive HPrp where
  | method (n : PKey)
  | accessor (n : PKey) (setter : Bool)
  | constructor
  | tag (s : String)
deriving DecidableEq, Repr

def HPrp.toPrp (c : Cls) : HPrp → Prp
  | .method n => .fn (.host c n)
  | .accessor n s => .acc (.host c n) (if s then some (.hostSet c n) else none)
  | .constructor => .fn (.ctor .builtin c)
  | .tag s => .tag s

/-- A time value (ECMA-262 Date objects); `none` is NaN. -/
abbrev T := Option Int

/-- The host: the own properties of `Map.prototype`, `Set.prototype`, `Date.prototype`,
    `URL.prototype` and `URLSearchParams.prototype` in order (`own`); its `Date` (the time value of
    `new Date(...args)`; the result of the function whose initial name is a reading name; the new
    time value and the result of a writing one), without the calls that throw; the URL Standard
    (`url`, `parser`). -/
structure Host (U : Type) where
  own : Cls → List (PKey × HPrp)
  dateOf : List Val → T
  dres : String → List Val → T → Val
  dset : String → List Val → T → T × Val
  url : FullURL.Oracle U
  parser : ELIntURL.Parser U
  u0 : U

/-! ### Objects -/

/-- The internal slots that the class of `svelte/reactivity` adds to a map or to a set
    (sec-sveltemap, sec-svelteset): [[KeySources]] or [[ValueSources]], [[VersionSource]],
    [[SizeSource]], and the sources. -/
structure Src where
  ks : List (Val × Nat)
  verS : Nat
  sizeS : Nat
  heap : Heap Int

/-- The internal slots that `SvelteDate` adds (sec-sveltedate): [[TimeSource]] (value and version) and
    [[MethodDeriveds]]. -/
structure DSrc where
  src : T
  tver : Nat
  ders : String → Option (SDate.DCell Val)

/-- The kind of a Map or Set iterator (ECMA-262 CreateMapIterator, CreateSetIterator). -/
inductive IKind where
  | keys | values | entries
deriving DecidableEq, Repr

/-- The internal slots of an object: [[MapData]] or [[SetData]] with ~empty~ for the deleted entries
    and, for an instance of the client class, its sources; [[DateValue]] likewise; an object of the
    heap of URLs and search params; a Map or Set iterator of the object `of`; no slot. -/
inductive Body where
  | map (raw : SD (Val × Val)) (src : Option Src)
  | set (raw : SD Val) (src : Option Src)
  | date (t : T) (src : Option DSrc)
  | uref (j : Nat)
  | iter (c : Cls) (of : Nat) (kind : IKind) (it : It)
  | plain

/-- The prototype objects of the realm: those of the built-in classes and of the classes of
    `svelte/reactivity`, %MapIteratorPrototype% and %SetIteratorPrototype%,
    %IteratorPrototype%, %Object.prototype%. -/
inductive P where
  | proto (s : Side) (c : Cls)
  | iter (c : Cls)
  | iterator
  | object
deriving DecidableEq, Repr

/-- [[Prototype]] of the prototype objects: `class SvelteMap extends Map` and so on
    (sec-reactive-builtins); ECMA-262 for the others. -/
def P.link : P → Option P
  | .proto .svelte c => some (.proto .builtin c)
  | .proto .builtin _ => some .object
  | .iter _ => some .iterator
  | .iterator => some .object
  | .object => none

/-- The prototype chain, at most `n` objects long. -/
def P.chainN : Nat → P → List P
  | 0, _ => []
  | n + 1, p => p :: match p.link with
    | none => []
    | some q => P.chainN n q

/-- The prototype chain. No chain is longer than three objects (`chain_complete`). -/
def P.chain (p : P) : List P := P.chainN 4 p

/-- An object created by a program: [[Prototype]] and internal slots. It has no own property. -/
structure Obj where
  proto : P
  body : Body

/-- The state of the realm: the variant of `svelte/reactivity`; the own properties of the prototypes
    of its classes; whether the first construction of a class has installed its methods
    (sec-svelteset-lazy-methods, sec-sveltedate-lazy-methods); the objects; the URLs and search params. -/
structure World (U : Type) where
  v : Variant
  sown : Cls → List (PKey × Prp)
  inited : Cls → Bool
  objs : List Obj
  uh : ELIntURL.Heap U

variable {U : Type}

/-- The properties that the class body defines, before any construction (sec-sveltemap,
    sec-svelteset, sec-sveltedate, sec-svelteurl, sec-svelteurlsearchparams). -/
def classBody : Cls → List (PKey × Prp)
  | .map => (.str "constructor", .fn (.ctor .svelte .map)) ::
      MapM.all.map fun m => (m.key, if m = .size then .acc (.ovr .map m.key) none else .fn (.ovr .map m.key))
  | .set => (.str "constructor", .fn (.ctor .svelte .set)) ::
      SetM.body.map fun m => (m.key, if m = .size then .acc (.ovr .set m.key) none else .fn (.ovr .set m.key))
  | .date => [(.str "constructor", .fn (.ctor .svelte .date))]
  | .url => (.str "constructor", .fn (.ctor .svelte .url)) ::
      UrlM.all.map fun m => (m.key, if m = .toString ∨ m = .toJSON then .fn (.ovr .url m.key)
        else .acc (.ovr .url m.key) (m.setter.map fun _ => .ovrSet .url m.key))
  | .params => (.str "constructor", .fn (.ctor .svelte .params)) ::
      ParM.all.map fun m => (m.key, if m = .size then .acc (.ovr .params m.key) none else .fn (.ovr .params m.key))

/-- The realm after the evaluation of the module in a variant. -/
def World.init (v : Variant) : World U :=
  { v, sown := classBody, inited := fun _ => false, objs := [], uh := ELIntURL.Heap.empty }

/-- Own property lookup (ECMA-262 OrdinaryGetOwnProperty) on a prototype object. -/
def ownProp (H : Host U) (w : World U) : P → PKey → Option Prp
  | .proto .builtin c, k => (alookup (H.own c) k).map (HPrp.toPrp c)
  | .proto .svelte c, k => alookup (w.sown c) k
  | .iter .map, .toStringTag => some (.tag "Map Iterator")
  | .iter .set, .toStringTag => some (.tag "Set Iterator")
  | _, _ => none

/-- Property lookup along the prototype chain (ECMA-262 OrdinaryGet). -/
def lookup (H : Host U) (w : World U) (p : P) (k : PKey) : Option Prp :=
  p.chain.findSome? fun q => ownProp H w q k

/-- OrdinaryHasInstance (ECMA-262): the prototype of the constructor is on the chain of the object. -/
def instanceOf (w : World U) (i : Nat) (s : Side) (c : Cls) : Bool :=
  match w.objs[i]? with
  | some o => decide (P.proto s c ∈ o.proto.chain)
  | none => false

/-! ### Results -/

/-- What an operation returns or observes: a value; the pair of an entry; the end of an iteration; the
    pairs (key, value) passed to the callback of `forEach`, in order (for the search params also the
    pairs that a drained iterator gives); Strings (`getAll`); a thrown TypeError; a function; a prototype
    object; a description of an own property; names; or an operation that the model does not cover. -/
inductive Out where
  | val (v : Val)
  | pair (a b : Val)
  | done
  | seen (l : List (Val × Val))
  | list (l : List Val)
  | typeError
  | func (f : Fn)
  | proto (p : P)
  | own (has same : Bool)
  | names (l : List String)
  | unmodelled
deriving DecidableEq, Repr

/-- The result of a built-in method, before an object is allocated: a value, the this value, a
    new iterator of the this value, or a new Set. -/
inductive NOut where
  | out (o : Out)
  | this
  | iter (k : IKind)
  | newSet (l : List Val)
deriving DecidableEq, Repr

/-- The argument with number `n`, or undefined. -/
def arg (args : List Val) (n : Nat) : Val := args[n]?.getD .undef

/-- ToString (ECMA-262) of the values passed to URLs and search params. -/
def Val.toStr : Val → String
  | .undef => "undefined" | .null => "null" | .bool b => toString b | .num n => toString n
  | .nan => "NaN" | .str s => s | .ref _ => "[object Object]"

/-! ### The built-in methods on the contents (ECMA-262, URL Standard) -/

/-- `Map.prototype.set` on [[MapData]] (ECMA-262): the value of the entry with the key is replaced, or
    an entry is appended. -/
def rawSet : SD (Val × Val) → Val → Val → SD (Val × Val)
  | [], k, v => [some (k, v)]
  | none :: l, k, v => none :: rawSet l k v
  | some (j, u) :: l, k, v => if j = k then some (j, v) :: l else some (j, u) :: rawSet l k v

/-- `Map.prototype.delete` on [[MapData]]: the entry becomes ~empty~. -/
def rawDel (l : SD (Val × Val)) (k : Val) : SD (Val × Val) :=
  l.map fun e => match e with
    | some (j, u) => if j = k then none else some (j, u)
    | none => none

/-- The value of a key, or undefined. -/
def valOf (d : List (Val × Val)) (k : Val) : Val := (alookup d k).getD .undef

/-- The methods of `Map.prototype` (ECMA-262) on [[MapData]]: the new [[MapData]] and the result. The
    second argument of `getOrInsertComputed` stands for a function that returns it. -/
def hostMap (m : MapM) (raw : SD (Val × Val)) (args : List Val) : SD (Val × Val) × NOut :=
  let d := compact raw
  let k := arg args 0
  let v := arg args 1
  match m with
  | .get => (raw, .out (.val (valOf d k)))
  | .has => (raw, .out (.val (.bool (decide (k ∈ akeys d)))))
  | .keys => (raw, .iter .keys)
  | .values => (raw, .iter .values)
  | .entries => (raw, .iter .entries)
  | .iterator => (raw, .iter .entries)
  | .forEach => (raw, .out (.seen d))
  | .size => (raw, .out (.val (.num d.length)))
  | .set => (rawSet raw k v, .this)
  | .delete => (rawDel raw k, .out (.val (.bool (decide (k ∈ akeys d)))))
  | .clear => (raw.map fun _ => none, .out (.val .undef))
  | .getOrInsert | .getOrInsertComputed =>
    if k ∈ akeys d then (raw, .out (.val (valOf d k))) else (rawSet raw k v, .out (.val v))

/-- The Set Record of the argument of a set method (ECMA-262 GetSetRecord): its `size` and the elements
    that its `keys()` gives. -/
structure SetRec where
  size : Int
  elems : List Val

/-- The set methods with an argument (ECMA-262 Set.prototype.union, intersection, difference,
    symmetricDifference, isSubsetOf, isSupersetOf, isDisjointFrom) on the elements `a`. -/
def setAlg (m : SetM) (a : List Val) (r : SetRec) : NOut :=
  let b := r.elems
  match m with
  | .union => .newSet (a ++ b.filter (· ∉ a))
  | .intersection =>
    .newSet (if (a.length : Int) ≤ r.size then a.filter (· ∈ b) else b.filter (· ∈ a))
  | .difference => .newSet (a.filter (· ∉ b))
  | .symmetricDifference => .newSet (a.filter (· ∉ b) ++ b.filter (· ∉ a))
  | .isSubsetOf => .out (.val (.bool (decide ((a.length : Int) ≤ r.size) && a.all (· ∈ b))))
  | .isSupersetOf => .out (.val (.bool (decide (r.size ≤ (a.length : Int)) && b.all (· ∈ a))))
  | .isDisjointFrom => .out (.val (.bool (a.all (· ∉ b))))
  | _ => .out .unmodelled

/-- The methods of `Set.prototype` (ECMA-262) on [[SetData]]; `other` is the Set Record of the first
    argument, or none if it has none. -/
def hostSet (m : SetM) (raw : SD Val) (args : List Val) (other : Option SetRec) : SD Val × NOut :=
  let l := compact raw
  let k := arg args 0
  match m with
  | .has => (raw, .out (.val (.bool (decide (k ∈ l)))))
  | .keys | .values | .iterator => (raw, .iter .values)
  | .entries => (raw, .iter .entries)
  | .size => (raw, .out (.val (.num l.length)))
  | .add => (SSet.Ext.sdWrite raw (.add k), .this)
  | .delete => (SSet.Ext.sdWrite raw (.delete k), .out (.val (.bool (decide (k ∈ l)))))
  | .clear => (SSet.Ext.sdWrite raw .clear, .out (.val .undef))
  | .forEach => (raw, .out (.seen (l.map fun x => (x, x))))
  | m => match other with
    | none => (raw, .out .typeError)
    | some r => (raw, setAlg m l r)

/-- The methods of `Date.prototype` on [[DateValue]] (the oracle `Host`). -/
def hostDate (H : Host U) (n : String) (t : T) (args : List Val) : T × NOut :=
  if isWriting n then ((H.dset n args t).1, .out (.val (H.dset n args t).2)) else (t, .out (.val (H.dres n args t)))

/-- The accessors and methods of `URL.prototype` on the URL record (the oracle `Host.url`). -/
def hostUrl (H : Host U) (m : UrlM) (u : U) : NOut :=
  match m with
  | .comp c => .out (.val (.str (H.url.get u c)))
  | .host => .out (.val (.str (H.url.host u)))
  | .origin => .out (.val (.str (H.url.origin u)))
  | .href | .toString | .toJSON => .out (.val (.str (H.url.href u)))
  | .searchParams => .out .unmodelled

/-- The writing method of `FullURL.lean` that a call is. -/
def ParM.write (m : ParM) (args : List Val) : Option FullURL.POp :=
  let n := (arg args 0).toStr
  let v := (arg args 1).toStr
  match m with
  | .append => some (.append n v)
  | .delete => some (.delete n (if arg args 1 = .undef then none else some v))
  | .set => some (.set n v)
  | .sort => some .sort
  | _ => none

/-- The writing methods of `URLSearchParams.prototype` on the list (URL Standard). -/
def hostParWrite (H : Host U) (L : FullURL.PList) : FullURL.POp → FullURL.PList
  | .append n v => L ++ [(n, v)]
  | .delete n ov => FullURL.pDelete L n ov
  | .set n v => FullURL.pSet L n v
  | .sort => H.url.sortL L

def strPairs (L : FullURL.PList) : List (Val × Val) := L.map fun p => (.str p.1, .str p.2)

/-- The reading methods of `URLSearchParams.prototype` on the list (URL Standard); an iterator is
    given as the pairs that it yields. -/
def parRead (H : Host U) (m : ParM) (L : FullURL.PList) (args : List Val) : Out :=
  let n := (arg args 0).toStr
  match m with
  | .get => .val ((L.lookup n).elim .null .str)
  | .getAll => .list ((FullURL.pGetAll L n).map .str)
  | .has => .val (.bool (FullURL.pHas L n (if arg args 1 = .undef then none else some (arg args 1).toStr)))
  | .toString => .val (.str (H.url.ser L))
  | .size => .val (.num L.length)
  | .keys => .list (L.map fun p => .str p.1)
  | .values => .list (L.map fun p => .str p.2)
  | .entries | .iterator | .forEach => .seen (strPairs L)
  | _ => .unmodelled

/-- The methods of `URLSearchParams.prototype` on the list. -/
def hostPar (H : Host U) (m : ParM) (L : FullURL.PList) (args : List Val) : FullURL.PList × NOut :=
  match m.write args with
  | some p => (hostParWrite H L p, .out (.val .undef))
  | none => (L, .out (parRead H m L args))

/-! ### Contents -/

/-- The internal slot of the built-in class, which the built-in methods read and write: [[MapData]],
    [[SetData]], [[DateValue]], the URL record, the list of pairs. -/
inductive Data (U : Type) where
  | map (raw : SD (Val × Val))
  | set (raw : SD Val)
  | date (t : T)
  | url (u : U)
  | params (L : FullURL.PList)

def Data.cls : Data U → Cls
  | .map _ => .map | .set _ => .set | .date _ => .date | .url _ => .url | .params _ => .params

/-- The contents of an object of the heap of URLs: the `searchParams` object of the `SvelteURL` at `j`
    holds its list there (`ELIntURL.HObj.params`). -/
def ucontents (uh : ELIntURL.Heap U) (j : Nat) : Option (Data U) :=
  match uh.objs[j]? with
  | some (.url u) => some (.url u)
  | some (.surl σ) => some (.url σ.url)
  | some (.sparams σ) => some (.params σ.list)
  | some (.bparams L) => some (.params L)
  | some (.params j') => match uh.objs[j']? with
    | some (.surl σ) => some (.params σ.list)
    | _ => none
  | _ => none

/-- The contents of an object, if it is an instance of one of the five classes. -/
def contents (w : World U) (i : Nat) : Option (Data U) :=
  match w.objs[i]? with
  | some ⟨_, .map raw _⟩ => some (.map raw)
  | some ⟨_, .set raw _⟩ => some (.set raw)
  | some ⟨_, .date t _⟩ => some (.date t)
  | some ⟨_, .uref j⟩ => ucontents w.uh j
  | _ => none

def Body.withData (b : Body) (d : Data U) : Body :=
  match b, d with
  | .map _ s, .map raw => .map raw s
  | .set _ s, .set raw => .set raw s
  | .date _ s, .date t => .date t s
  | b, _ => b

/-- An object of the heap of URLs with other contents; its sources are not written. -/
def HObj.withData (o : ELIntURL.HObj U) (d : Data U) : ELIntURL.HObj U :=
  match o, d with
  | .url _, .url u => .url u
  | .surl σ, .url u => .surl { σ with url := u }
  | .surl σ, .params L => .surl { σ with list := L }
  | .sparams σ, .params L => .sparams { σ with list := L }
  | .bparams _, .params L => .bparams L
  | o, _ => o

/-- The object of the heap of URLs that holds the contents of the object `j`. -/
def holder (uh : ELIntURL.Heap U) (j : Nat) : Nat :=
  match uh.objs[j]? with
  | some (.params j') => j'
  | _ => j

/-- The effect of a built-in method on the contents of the object `i`. -/
def setContents (w : World U) (i : Nat) (d : Data U) : World U :=
  match w.objs[i]? with
  | some ⟨_, .uref j⟩ =>
    { w with uh := { w.uh with objs := w.uh.objs.modify (holder w.uh j) (HObj.withData · d) } }
  | _ => { w with objs := w.objs.modify i fun o => { o with body := o.body.withData d } }

/-- The body of the object `i`. -/
def bodyOf (w : World U) (i : Nat) : Option Body := w.objs[i]?.map Obj.body

/-- GetSetRecord (ECMA-262) of a set: `size` is that of its prototype, which for an instance of
    the client class is the value of [[SizeSource]] (sec-svelteset-size). -/
def setRec (w : World U) : Val → Option SetRec
  | .ref j => match bodyOf w j with
    | some (.set raw none) => some ⟨(compact raw).length, compact raw⟩
    | some (.set raw (some s)) => some ⟨s.heap.val s.sizeS, compact raw⟩
    | _ => none
  | _ => none

/-- A built-in method of the class `c` with the initial name `k` applied to contents: a TypeError
    (`none`) when they are not those of an instance of `c` (ECMA-262 RequireInternalSlot; the brand
    check of Web IDL). -/
def hostData (H : Host U) (c : Cls) (k : PKey) (args : List Val) (other : Option SetRec) :
    Data U → Option (Data U × NOut)
  | .map raw => if c = .map then
      some (match MapM.of k with
        | some m => let r := hostMap m raw args; (.map r.1, r.2)
        | none => (.map raw, .out .unmodelled)) else none
  | .set raw => if c = .set then
      some (match SetM.of k with
        | some m => let r := hostSet m raw args other; (.set r.1, r.2)
        | none => (.set raw, .out .unmodelled)) else none
  | .date t => if c = .date then
      some (match k with
        | .str n => let r := hostDate H n t args; (.date r.1, r.2)
        | _ => (.date t, .out .unmodelled)) else none
  | .url u => if c = .url then
      some (.url u, match UrlM.of k with
        | some m => hostUrl H m u
        | none => .out .unmodelled) else none
  | .params L => if c = .params then
      some (match ParM.of k with
        | some m => let r := hostPar H m L args; (.params r.1, r.2)
        | none => (.params L, .out .unmodelled)) else none

/-! ### Allocation and construction -/

def World.push (w : World U) (o : Obj) : World U := { w with objs := w.objs ++ [o] }

/-- The arguments of a construction: entries, elements, the arguments of `Date`, a URL string, the list
    that `new URLSearchParams(init)` creates. -/
inductive Init where
  | map (l : List (Val × Val))
  | set (l : List Val)
  | date (args : List Val)
  | url (s : String)
  | params (L : FullURL.PList)
deriving Repr

def Init.cls : Init → Cls
  | .map _ => .map | .set _ => .set | .date _ => .date | .url _ => .url | .params _ => .params

def rawMap (l : List (Val × Val)) : SD (Val × Val) := l.foldl (fun d p => rawSet d p.1 p.2) []
def rawSetOf (l : List Val) : SD Val := l.foldl (fun d x => SSet.Ext.sdWrite d (.add x)) []

/-- The host's `Date` as the oracle of `Date.lean`: the reading method that the property `m` of
    `Date.prototype` has. -/
def dateOracle (H : Host U) : SDate.Oracle T Val String where
  seqT a b := match a, b with
    | some x, some y => decide (x = y)
    | _, _ => false
  seqR := Val.seq
  res m t := match alookup (H.own .date) (.str m) with
    | some (.method (.str n)) => H.dres n [] t
    | _ => .undef

/-- The first construction of a `SvelteSet` (sec-svelteset-lazy-methods). -/
def installSet (own : List (PKey × Prp)) : List (PKey × Prp) :=
  SetM.lazy.foldl (fun own m => aset own m.key (.fn (.ovr .set m.key))) own

/-- One name of the enumeration of the first construction of a `SvelteDate`
    (sec-sveltedate-lazy-methods). -/
def installDate1 (own : List (PKey × Prp)) : PKey → List (PKey × Prp)
  | .str n =>
    let own := if isReading n then aset own (.str n) (.fn (.ovr .date (.str n))) else own
    if isWriting n then aset own (.str n) (.fn (.ovr .date (.str n))) else own
  | _ => own

/-- The first construction of a class: the methods that it installs on the prototype. For `SvelteDate`,
    the own property names of the host's `Date.prototype` are enumerated. -/
def install (H : Host U) (c : Cls) (w : World U) : World U :=
  if w.inited c then w
  else match c with
    | .set => { w with inited := fun x => x = .set || w.inited x,
                       sown := fun x => if x = .set then installSet (w.sown .set) else w.sown x }
    | .date => { w with inited := fun x => x = .date || w.inited x,
                        sown := fun x => if x = .date then (akeys (H.own .date)).foldl installDate1 (w.sown .date)
                          else w.sown x }
    | _ => w

/-- The slots of a new `SvelteMap` or `SvelteSet`, from `SMap.create`. -/
def srcOf {V : Type} (m : SMap.St Val V) : Src := ⟨m.ks, m.verS, m.sizeS, m.heap⟩

/-- `new C(init)` for a built-in class or for a class of the client variant (sec-sveltemap-constructor,
    sec-svelteset-constructor, sec-sveltedate-constructor, sec-svelteurl-constructor,
    sec-svelteurlsearchparams-constructor). The new object is the next one; a `SvelteURL` is
    followed by its `searchParams` object. A URL that cannot be parsed is a TypeError. -/
def construct (H : Host U) (w : World U) (s : Side) (init : Init) : World U × Out :=
  let n := w.objs.length
  let proto := P.proto s init.cls
  match init with
  | .map l =>
    (w.push ⟨proto, .map (rawMap l) (if s = .svelte then some (srcOf (SMap.create l)) else none)⟩, .val (.ref n))
  | .set l =>
    let w' := w.push ⟨proto, .set (rawSetOf l) (if s = .svelte then some (srcOf (SSet.create l)) else none)⟩
    (if s = .svelte then install H .set w' else w', .val (.ref n))
  | .date args =>
    let t := H.dateOf args
    let w' := w.push ⟨proto, .date t (if s = .svelte then some ⟨t, 0, fun _ => none⟩ else none)⟩
    (if s = .svelte then install H .date w' else w', .val (.ref n))
  | .url str =>
    let j := w.uh.objs.length
    let r := ELIntURL.hstep H.url H.parser H.u0 w.uh
      (match s with | .svelte => .newURL (.str str) none | .builtin => .newBuiltin (.str str) none)
    if r.2 = .typeError then (w, .typeError)
    else
      let w1 := { w with uh := r.1 }.push ⟨proto, .uref j⟩
      (if s = .svelte then w1.push ⟨.proto .svelte .params, .uref (j + 1)⟩ else w1, .val (.ref n))
  | .params L =>
    let j := w.uh.objs.length
    let r := ELIntURL.hstep H.url H.parser H.u0 w.uh
      (match s with | .svelte => .newParams L | .builtin => .newBParams L)
    ({ w with uh := r.1 }.push ⟨proto, .uref j⟩, .val (.ref n))

/-- The value of a result: iterators and sets are new objects; a set method of the class `s` returns
    an instance of `s` (sec-svelteset-read-methods step 5). -/
def finish (H : Host U) (w : World U) (s : Side) (c : Cls) (i : Nat) : NOut → World U × Out
  | .out o => (w, o)
  | .this => (w, .val (.ref i))
  | .iter k => (w.push ⟨.iter c, .iter c i k SSet.Ext.It.new⟩, .val (.ref w.objs.length))
  | .newSet l => construct H w s (.set l)

/-- A call of a built-in method of the class `c` with the object `i` as the this value. -/
def callHost (H : Host U) (w : World U) (c : Cls) (k : PKey) (i : Nat) (args : List Val) : World U × Out :=
  match contents w i with
  | none => (w, .typeError)
  | some d => match hostData H c k args (setRec w (arg args 0)) d with
    | none => (w, .typeError)
    | some r => finish H (setContents w i r.1) .builtin c i r.2

/-! ### The overriding methods -/

/-- The state of `Map.lean` that the slots of an instance are. -/
def toMap (raw : SD (Val × Val)) (s : Src) : SMap.St Val Val :=
  { data := compact raw, ks := s.ks, verS := s.verS, sizeS := s.sizeS, heap := s.heap }

/-- The state of `SetReq.lean` that the slots of an instance are. -/
def toSet (raw : SD Val) (s : Src) : SSet.St Val :=
  { data := (compact raw).map fun k => (k, ()), ks := s.ks, verS := s.verS, sizeS := s.sizeS, heap := s.heap }

/-- The methods of `SvelteMap.prototype` that perform RequireInternalSlot([[KeySources]]), after it
    (sec-sveltemap-reading, sec-sveltemap-writing): the new [[MapData]], the new slots, the result.
    `set` performs step 8.b, which is optional. -/
def ovrMap (m : MapM) (raw : SD (Val × Val)) (s : Src) (args : List Val) : SD (Val × Val) × Src × NOut :=
  let k := arg args 0
  let v := arg args 1
  let st := toMap raw s
  match m with
  | .get =>
    let r := SMap.read st (.get k)
    (raw, srcOf r.2.2, .out (.val (match r.1 with | .opt o => o.getD .undef | _ => .undef)))
  | .has =>
    let r := SMap.read st (.has k)
    (raw, srcOf r.2.2, .out (.val (match r.1 with | .bool b => .bool b | _ => .undef)))
  | .keys => (raw, srcOf (SMap.read st .keys).2.2, (hostMap .keys raw []).2)
  | .values => (raw, srcOf (SMap.read st .values).2.2, (hostMap .values raw []).2)
  | .entries => (raw, srcOf (SMap.read st .values).2.2, (hostMap .entries raw []).2)
  | .forEach => (raw, srcOf (SMap.read st .values).2.2, (hostMap .forEach raw args).2)
  | .size => (raw, srcOf (SMap.read st .size).2.2, .out (.val (.num (compact raw).length)))
  | .set => ((hostMap .set raw args).1, srcOf (SMap.write Val.seq st (.set k v true)), .this)
  | .delete => ((hostMap .delete raw args).1, srcOf (SMap.write Val.seq st (.delete k)), (hostMap .delete raw args).2)
  | .clear =>
    if compact raw = [] then (raw, s, .out (.val .undef))
    else ((hostMap .clear raw []).1, srcOf (SMap.write Val.seq st .clear), .out (.val .undef))
  | .iterator | .getOrInsert | .getOrInsertComputed => (raw, s, .out .unmodelled)

/-- `add` on the slots of a `SvelteSet` (sec-svelteset-add step 4), when the element is new: [[SizeSource]]
    and [[VersionSource]] are written, and no value source is created. -/
def addSrc (s : Src) (n : Nat) : Src := { s with heap := incr (s.heap.iset s.sizeS n) s.verS }

/-- The methods of `SvelteSet.prototype` that perform RequireInternalSlot([[ValueSources]]), after it
    (sec-svelteset-reading, sec-svelteset-writing). The methods of sec-svelteset-read-methods read
    [[VersionSource]] and call the method of `Set.prototype` with the same name, which `native` gives:
    none if the host has none, and then the call is a TypeError. -/
def ovrSet (H : Host U) (m : SetM) (raw : SD Val) (s : Src) (args : List Val) (other : Option SetRec) :
    SD Val × Src × NOut :=
  let k := arg args 0
  let l := compact raw
  match m with
  | .has => (raw, srcOf (SSet.read (toSet raw s) (.has k)).2.2, (hostSet .has raw args none).2)
  | .values => (raw, srcOf (SSet.read (toSet raw s) .values).2.2, (hostSet .values raw [] none).2)
  | .entries => (raw, srcOf (SSet.read (toSet raw s) .values).2.2, (hostSet .entries raw [] none).2)
  | .size => (raw, srcOf (SSet.read (toSet raw s) .size).2.2, .out (.val (.num (s.heap.val s.sizeS))))
  | .add =>
    if k ∈ l then (raw, s, .this)
    else ((hostSet .add raw args none).1, addSrc s (compact (hostSet .add raw args none).1).length, .this)
  | .delete => ((hostSet .delete raw args none).1, srcOf (SSet.write (toSet raw s) (.delete k)), (hostSet .delete raw args none).2)
  | .clear =>
    if l = [] then (raw, s, .out (.val .undef))
    else ((hostSet .clear raw [] none).1, srcOf (SSet.write (toSet raw s) .clear), .out (.val .undef))
  | .keys | .iterator => (raw, s, .out .unmodelled)
  | m =>
    (raw, srcOf (SSet.read (toSet raw s) .values).2.2,
      match alookup (H.own .set) m.key with
      | some (.method n) => match SetM.of n with
        | some m' => (hostSet m' raw args other).2
        | none => .out .unmodelled
      | _ => .out .typeError)

/-- The state of `Date.lean` that the slots of a `SvelteDate` are. -/
def toDate (t : T) (s : DSrc) : SDate.St T Val String := { time := t, src := s.src, tver := s.tver, ders := s.ders }

/-- The slots of a state of `Date.lean`. -/
def dsrcOf (σ : SDate.St T Val String) : DSrc := ⟨σ.src, σ.tver, σ.ders⟩

/-- A reading or writing method installed on `SvelteDate.prototype`, after RequireInternalSlot
    ([[TimeSource]]) (sec-sveltedate-reading, sec-sveltedate-writing): it calls the function that is the
    property `n` of `Date.prototype`. -/
def ovrDate (H : Host U) (n : String) (t : T) (s : DSrc) (args : List Val) : T × DSrc × NOut :=
  if isWriting n then
    match alookup (H.own .date) (.str n) with
    | some (.method (.str n')) =>
      let r := H.dset n' args t
      (r.1, dsrcOf (SDate.write (dateOracle H) (toDate t s) r.1), .out (.val r.2))
    | _ => (t, s, .out .typeError)
  else if args = [] then
    let r := SDate.readNo (dateOracle H) (toDate t s) n
    (t, dsrcOf r.2.2, .out (.val r.1))
  else match alookup (H.own .date) (.str n) with
    | some (.method (.str n')) => (t, s, .out (.val (H.dres n' args t)))
    | _ => (t, s, .out .typeError)

/-- A getter of `SvelteURL.prototype` that reads component sources (sec-svelteurl-getters), from
    `FullURL.result`. -/
def ovrUrl (H : Host U) (σ : FullURL.St U) (r : FullURL.Read) : Out :=
  match FullURL.result H.url σ r with
  | .str s => .val (.str s)
  | .list L => .seen (strPairs L)

/-- Get(O, k) and Invoke(O, k, args) (ECMA-262), with `call` for the call of a function. -/
def getW (H : Host U) (call : World U → Fn → Nat → List Val → World U × Out) (w : World U) (i : Nat) (k : PKey) :
    World U × Out :=
  match w.objs[i]? with
  | none => (w, .typeError)
  | some o => match lookup H w o.proto k with
    | some (.fn f) => (w, .func f)
    | some (.acc g _) => call w g i []
    | some (.tag s) => (w, .val (.str s))
    | none => (w, .val .undef)

def invokeW (H : Host U) (call : World U → Fn → Nat → List Val → World U × Out) (w : World U) (i : Nat) (k : PKey)
    (args : List Val) : World U × Out :=
  match w.objs[i]? with
  | none => (w, .typeError)
  | some o => match lookup H w o.proto k with
    | some (.fn f) => call w f i args
    | _ => (w, .typeError)

def setBody (w : World U) (i : Nat) (b : Body) : World U :=
  { w with objs := w.objs.modify i fun o => { o with body := b } }

/-- The position of an object in the heap of URLs. -/
def urefOf (w : World U) (i : Nat) : Option Nat :=
  match bodyOf w i with
  | some (.uref j) => some j
  | _ => none

/-- The call of a function with the object `i` as the this value. The depth bounds the calls that a
    method makes by Invoke or Get; the deepest are three (`SvelteSet.prototype[@@iterator]`, `keys`,
    `values`). A constructor called without `new` is a TypeError. -/
def call (H : Host U) : Nat → World U → Fn → Nat → List Val → World U × Out
  | 0, w, _, _, _ => (w, .unmodelled)
  | n + 1, w, f, i, args =>
    match f with
    | .ctor _ _ => (w, .typeError)
    -- Date.prototype[@@toPrimitive] (ECMA-262): OrdinaryToPrimitive by the hint
    | .host .date .toPrimitive =>
      invokeW H (call H n) w i (.str (if arg args 0 = .str "number" then "valueOf" else "toString")) []
    | .host c k => callHost H w c k i args
    | .hostSet _ k =>
      match contents w i, (UrlM.of k).bind UrlM.setter with
      | some (.url u), some s => (setContents w i (.url (H.url.set u s (arg args 0).toStr)), .val .undef)
      | _, _ => (w, .typeError)
    | .ovrSet _ k =>
      match urefOf w i, (UrlM.of k).bind UrlM.setter with
      | some j, some s =>
        let r := ELIntURL.hstep H.url H.parser H.u0 w.uh (.set j s (arg args 0).toStr)
        if r.2 = .typeError then (w, .typeError) else ({ w with uh := r.1 }, .val .undef)
      | _, _ => (w, .typeError)
    | .ovr .map k =>
      match MapM.of k with
      | none => (w, .unmodelled)
      | some .iterator => invokeW H (call H n) w i (.str "entries") []
      | some .getOrInsert =>
        match bodyOf w i with
        | some (.map raw _) =>
          if arg args 0 ∈ akeys (compact raw) then invokeW H (call H n) w i (.str "get") [arg args 0]
          else
            let r := invokeW H (call H n) w i (.str "set") [arg args 0, arg args 1]
            if r.2 = .typeError then r else invokeW H (call H n) r.1 i (.str "get") [arg args 0]
        | _ => (w, .typeError)
      | some .getOrInsertComputed =>
        match bodyOf w i with
        | some (.map raw s) =>
          if args.length < 2 then (w, .typeError)
          else if arg args 0 ∈ akeys (compact raw) then invokeW H (call H n) w i (.str "get") [arg args 0]
          else if s.isNone then (w, .typeError)
          else
            let r := invokeW H (call H n) w i (.str "set") [arg args 0, arg args 1]
            if r.2 = .typeError then r else invokeW H (call H n) r.1 i (.str "get") [arg args 0]
        | _ => (w, .typeError)
      | some m =>
        match bodyOf w i with
        | some (.map raw (some s)) =>
          let r := ovrMap m raw s args
          finish H (setBody w i (.map r.1 (some r.2.1))) .svelte .map i r.2.2
        | _ => (w, .typeError)
    | .ovr .set k =>
      match SetM.of k with
      | none => (w, .unmodelled)
      | some .iterator => invokeW H (call H n) w i (.str "keys") []
      | some .keys => invokeW H (call H n) w i (.str "values") []
      | some m =>
        match bodyOf w i with
        | some (.set raw (some s)) =>
          let r := ovrSet H m raw s args (setRec w (arg args 0))
          finish H (setBody w i (.set r.1 (some r.2.1))) .svelte .set i r.2.2
        | _ => (w, .typeError)
    | .ovr .date k =>
      match k, bodyOf w i with
      | .str m, some (.date t (some s)) =>
        let r := ovrDate H m t s args
        finish H (setBody w i (.date r.1 (some r.2.1))) .svelte .date i r.2.2
      | _, _ => (w, .typeError)
    | .ovr .url k =>
      match UrlM.of k with
      | none => (w, .unmodelled)
      | some .toString => getW H (call H n) w i (.str "href")
      | some .toJSON => getW H (call H n) w i (.str "href")
      | some m =>
        match (urefOf w i).bind (w.uh.objs[·]?) with
        | some (.surl σ) =>
          (w, match m with
            | .comp c => ovrUrl H σ (.comp c)
            | .host => ovrUrl H σ .host
            | .origin => ovrUrl H σ .origin
            | .href => ovrUrl H σ .href
            | _ => .val (.ref (i + 1)))
        | _ => (w, .typeError)
    | .ovr .params k =>
      match ParM.of k with
      | none => (w, .unmodelled)
      | some .iterator => invokeW H (call H n) w i (.str "entries") []
      | some m =>
        match urefOf w i with
        | none => (w, .typeError)
        | some j =>
          match w.uh.objs[j]?, contents w i with
          | some (.bparams _), _ => (w, .typeError)
          | _, some (.params L) =>
            match m.write args with
            | some p =>
              let r := ELIntURL.hstep H.url H.parser H.u0 w.uh (.pmethod j p)
              if r.2 = .typeError then (w, .typeError) else ({ w with uh := r.1 }, .val .undef)
            | none => (w, parRead H m L args)
          | _, _ => (w, .typeError)

/-! ### The modules and their exports -/

/-- The three modules of this chapter (sec-stdlib-reactivity). -/
inductive Mod where
  | reactivity
  | window
  | store
deriving DecidableEq, Repr

/-- The value of an exported binding: a class, a function, or an object with an accessor `current`
    (sec-createreactivevalue) whose value in a browser is the property `prop` of `window` or, for
    `online`, of `navigator`. -/
inductive Bind where
  | cls (s : Side) (c : Cls)
  | fn
  | current (prop : String)
deriving DecidableEq, Repr

/-- The name under which a class is exported (sec-svelte-reactivity). -/
def Cls.exportName : Cls → String
  | .map => "SvelteMap" | .set => "SvelteSet" | .date => "SvelteDate" | .url => "SvelteURL"
  | .params => "SvelteURLSearchParams"

/-- The environment of a module after its evaluation: the exported bindings of
    `svelte/reactivity` (sec-svelte-reactivity), whose server variant binds the built-in classes
    (sec-stdlib-reactivity-variants); of `svelte/reactivity/window`, which has one variant
    (sec-svelte-reactivity-window-exports); of `svelte/store` (sec-svelte-store). `MediaQuery` is a class
    and so a function for `typeof`. -/
def moduleEnv : Mod → Variant → List (String × Bind)
  | .reactivity, v =>
    let s := match v with | .client => Side.svelte | .server => .builtin
    [("SvelteDate", .cls s .date), ("SvelteSet", .cls s .set), ("SvelteMap", .cls s .map), ("SvelteURL", .cls s .url),
     ("SvelteURLSearchParams", .cls s .params), ("MediaQuery", .fn), ("createSubscriber", .fn)]
  | .window, _ =>
    [("scrollX", .current "scrollX"), ("scrollY", .current "scrollY"), ("innerWidth", .current "innerWidth"),
     ("innerHeight", .current "innerHeight"), ("outerWidth", .current "outerWidth"),
     ("outerHeight", .current "outerHeight"), ("screenLeft", .current "screenLeft"),
     ("screenTop", .current "screenTop"), ("online", .current "onLine"),
     ("devicePixelRatio", .current "devicePixelRatio")]
  | .store, _ =>
    [("derived", .fn), ("get", .fn), ("readable", .fn), ("readonly", .fn), ("writable", .fn), ("toStore", .fn),
     ("fromStore", .fn)]

/-- The class that `m.SvelteX` names in the variant of the realm. -/
def sideOf (w : World U) (s : Side) (c : Cls) : Side :=
  match s with
  | .builtin => .builtin
  | .svelte => match alookup (moduleEnv .reactivity w.v) c.exportName with
    | some (.cls s _) => s
    | _ => .builtin

/-! ### Programs -/

/-- An operation of a program; `.svelte` names the class that the module `svelte/reactivity` exports in
    the variant of the realm.
    `new`: `new C(init)`. `method`: `o[k](...args)`. `get`: `o[k]`. `set`: `o[k] = v`. `call`:
    `C.prototype[k].call(o, ...args)`, for an accessor its getter. `callSet`: the setter of the
    accessor `k` of `C.prototype`. `query`: the getter of `URL.prototype.searchParams` called with `o`,
    then the method or accessor `k` of the built-in `URLSearchParams` that it returns. `next`: `o.next()` of an iterator. `instanceof`: `o instanceof C`.
    `tag`: `Object.prototype.toString.call(o)`. `protoOf`: `Object.getPrototypeOf(o)`.
    `own`: whether the prototype of the exported class has the own property `k`, and whether its value
    is that of the property `k` of the built-in prototype. `names`: the export names of a module.
    `typeof`: `typeof` of an exported binding. `current`: whether it has a property `current`. -/
inductive Op where
  | new (s : Side) (init : Init)
  | method (i : Nat) (k : PKey) (args : List Val)
  | get (i : Nat) (k : PKey)
  | set (i : Nat) (k : PKey) (v : Val)
  | call (s : Side) (c : Cls) (k : PKey) (i : Nat) (args : List Val)
  | callSet (s : Side) (c : Cls) (k : PKey) (i : Nat) (v : Val)
  | query (i : Nat) (k : PKey) (args : List Val)
  | next (i : Nat)
  | instanceof (i : Nat) (s : Side) (c : Cls)
  | tag (i : Nat)
  | protoOf (i : Nat)
  | own (c : Cls) (k : PKey)
  | names (m : Mod)
  | typeof (m : Mod) (n : String)
  | current (m : Mod) (n : String)
deriving Repr

/-- The bound of the depth of calls (`call`). -/
def depth : Nat := 5

/-- `next()` of a Map or Set iterator (ECMA-262 %MapIteratorPrototype%.next), over the contents that
    the iterated object has now. -/
def nextOp (w : World U) (i : Nat) : World U × Out :=
  match bodyOf w i with
  | some (.iter c o kind it) =>
    match contents w o with
    | some (.map raw) =>
      let r := SSet.Ext.next raw it
      (setBody w i (.iter c o kind r.2), match r.1 with
        | none => .done
        | some (k, v) => match kind with
          | .keys => .val k
          | .values => .val v
          | .entries => .pair k v)
    | some (.set raw) =>
      let r := SSet.Ext.next raw it
      (setBody w i (.iter c o kind r.2), match r.1 with
        | none => .done
        | some k => match kind with
          | .entries => .pair k k
          | _ => .val k)
    | _ => (w, .typeError)
  | _ => (w, .typeError)

/-- Object.prototype.toString (ECMA-262). -/
def tagOf (H : Host U) (w : World U) (o : Obj) : String :=
  "[object " ++ (match lookup H w o.proto .toStringTag with
    | some (.tag s) => s
    | _ => match o.body with
      | .date _ _ => "Date"
      | _ => "Object") ++ "]"

/-- A method or accessor `k` of the built-in `searchParams` object of the URL record `u` (URL Standard): its
    list is that of the query of the URL, and a writing method updates the query of the URL to the
    serialization of the new list. The new URL record and the result. -/
def queryCall (H : Host U) (u : U) (k : PKey) (args : List Val) : U × Out :=
  let L := H.url.params u
  let on (n : PKey) : U × Out := match ParM.of n with
    | none => (u, .unmodelled)
    | some m => match m.write args with
      | some p => (H.url.set u (.comp .search) (FullURL.searchStr (H.url.ser (hostParWrite H L p))), .val .undef)
      | none => (u, parRead H m L args)
  match alookup (H.own .params) k with
  | some (.method n) => on n
  | some (.accessor n _) => on n
  | _ => (u, .typeError)

/-- One operation. -/
def step (H : Host U) (w : World U) : Op → World U × Out
  | .new s init => construct H w (sideOf w s init.cls) init
  | .method i k args => invokeW H (call H depth) w i k args
  | .get i k => getW H (call H depth) w i k
  | .set i k v => match w.objs[i]? with
    | none => (w, .typeError)
    | some o => match lookup H w o.proto k with
      | some (.acc _ (some f)) => call H depth w f i [v]
      | _ => (w, .unmodelled)
  | .call s c k i args => match ownProp H w (.proto (sideOf w s c) c) k with
    | some (.fn f) => call H depth w f i args
    | some (.acc g _) => call H depth w g i args
    | _ => (w, .typeError)
  | .callSet s c k i v => match ownProp H w (.proto (sideOf w s c) c) k with
    | some (.acc _ (some f)) => call H depth w f i [v]
    | _ => (w, .typeError)
  | .query i k args => match contents w i with
    | some (.url u) => let r := queryCall H u k args; (setContents w i (.url r.1), r.2)
    | _ => (w, .typeError)
  | .next i => nextOp w i
  | .instanceof i s c => (w, .val (.bool (instanceOf w i (sideOf w s c) c)))
  | .tag i => (w, match w.objs[i]? with
    | some o => .val (.str (tagOf H w o))
    | none => .typeError)
  | .protoOf i => (w, match w.objs[i]? with
    | some o => .proto o.proto
    | none => .typeError)
  | .own c k =>
    let p := ownProp H w (.proto (sideOf w .svelte c) c) k
    (w, .own p.isSome (p == ownProp H w (.proto .builtin c) k))
  | .names m => (w, .names (akeys (moduleEnv m w.v)))
  | .typeof m n => (w, .val (.str (match alookup (moduleEnv m w.v) n with
    | some (.current _) => "object"
    | some _ => "function"
    | none => "undefined")))
  | .current m n => (w, .val (.bool (match alookup (moduleEnv m w.v) n with
    | some (.current _) => true
    | _ => false)))

/-- A program: the final state and the results in order. -/
def run (H : Host U) : World U → List Op → World U × List Out
  | w, [] => (w, [])
  | w, o :: os =>
    let r := step H w o
    let q := run H r.1 os
    (q.1, r.2 :: q.2)

/-- The state after a program that runs from the evaluation of the modules in the variant `v`. -/
def after (H : Host U) (v : Variant) (ops : List Op) : World U := (run H (World.init v) ops).1

end Pkg20StdlibReactivity01
end SvelteStdlib
