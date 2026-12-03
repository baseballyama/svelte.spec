/-
  Annex D.1, reactivity values: deeply reactive state proxies (sec-state-proxies), state fields
  of classes (sec-state-fields), state of modules (sec-state-modules-runtime) and
  `$state.snapshot` (sec-state-snapshot), as operations on a memory of objects and on the
  values of sources.

  An operation does not change the machine of `Theorems.lean` directly: it returns the list of
  the Get, Set and CreateSource operations (`Act`) that it performs on sources, in order, and
  `ValuesMachine.lean` performs them on the machine. The values of the sources (`Ctx.σ`) are
  those of the machine; `Ctx.σ` follows Set exactly as the machine does (`σset`).

  The fragment of ECMAScript objects that the model has (see Annex D.1, simplifications): the
  targets are ordinary objects whose prototype is %Object.prototype% or %Array.prototype%, with
  own enumerable, writable, configurable data properties only (no accessors, no frozen or
  non-extensible objects, no inherited keys other than those of the prototypes, which no
  program of the model reads), and with string keys only (no symbols). Other objects are class
  instances with state fields, or opaque objects that are not proxyable.
-/
import SvelteReactivity.ValuesDomain

namespace SvelteReactivity.Values

/-- A property key (sec-state-proxy-records): an array index (the String `ToString(n)`), or any
  other String. -/
inductive Key where
  | idx (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

/-- The key `"length"` (sec-stateproxyset). -/
def Key.length : Key := .str "length"

/-- The number of a key that is an array index (step 10.a of sec-stateproxyset): an array index
  is its own number; any other String (for example `"01"`, `" 1 "` or `""`) is not an array
  index. The oracle is not needed; the parameter keeps the uses of the earlier version. -/
def Key.num {P : Type} (_O : PrimOracle P) : Key → Option Nat
  | .idx n => some n
  | .str _ => none

/-- A state proxy record (sec-state-proxy-records): [[Target]] (an address), [[Sources]] (an
  ordered map from keys to source numbers, in the order of creation), [[Version]] (a source
  number) and [[IsArray]]. -/
structure PRec where
  target : Nat
  sources : List (Key × Nat)
  version : Nat
  isArray : Bool
  deriving DecidableEq, Repr

/-- An object of the memory, by kind:
  * `plain arr props len`: an ordinary object (`arr` false) or array (`arr` true) whose
    prototype is %Object.prototype% or %Array.prototype%, with its own data properties in the
    order of [[OwnPropertyKeys]] (an array also has its `length`, `len`); this is what object and
    array literals create, and what `$state.snapshot` returns;
  * `proxy r`: a state proxy (sec-state-proxy-records);
  * `inst fields`: an instance of a class with state fields (sec-state-fields): for each state
    field, its name, its source, and whether it is a `$state.raw` field;
  * `other cloneable`: any other object (a `Date`, `Map`, function, DOM node, an instance of a
    class without state fields...), opaque to the model; `cloneable` tells whether the structured
    clone algorithm can copy it (step 3 of sec-snapshot-clone). -/
inductive Obj (P : Type) where
  | plain (arr : Bool) (props : List (Key × JV P)) (len : Nat)
  | proxy (r : PRec)
  | inst (fields : List (String × Nat × Bool))
  | other (cloneable : Bool)
  deriving Repr

/-- A Get (tracked read), Set, or CreateSource of a source, as performed by an operation (sec-get, sec-set, sec-createsource). -/
inductive Act (P : Type) where
  | get (i : Nat)
  | set (i : Nat) (v : Val P)
  | create (i : Nat) (v : Val P)
  deriving DecidableEq, Repr

/-- The state an operation works on: the memory of objects (an address is an index of `heap`),
  the number of the next source to create, and the operations on sources performed so far
  (`acts`) (sec-state-proxy-records). -/
structure Ctx (P : Type) where
  heap : List (Obj P)
  nsrc : Nat
  acts : List (Act P)

/-- What an operation reads but never changes: the oracle of primitives, and the values of the
  sources when the operation started (those of the machine). The current values of the sources
  (`Ctx.val`) are computed from `σ0` and the operations performed since, so that they are, by
  definition, what the machine gives when it performs them (`ValuesMachine.lean`) (sec-reactivity-sources). -/
structure Env (P : Type) where
  O : PrimOracle P
  σ0 : Nat → Val P

variable {P : Type} [DecidableEq P] (E : Env P)

/-- The values of the sources after one operation on sources: a Get changes nothing, a Set
  changes the value unless [[Equals]] finds it equal (`σset`, sec-internalset), and
  CreateSource gives the new source its initial value (sec-createsource). -/
def stepσ (O : PrimOracle P) (σ : Nat → Val P) : Act P → Nat → Val P
  | .get _ => σ
  | .set i v => σset O σ i v
  | .create i v => fset σ i v

/-- The values of the sources after a list of operations (sec-internalset, sec-createsource). -/
def applyσ (O : PrimOracle P) (σ : Nat → Val P) (l : List (Act P)) : Nat → Val P :=
  l.foldl (stepσ O) σ

/-- The current values of the sources ([[Value]] of each source, sec-reactivity-sources). -/
def Ctx.val (c : Ctx P) (E : Env P) : Nat → Val P := applyσ E.O E.σ0 c.acts



namespace Ctx

/-- CreateSource(v) (sec-createsource): a new source, numbered `nsrc`. -/
def newSrc (v : Val P) (c : Ctx P) : Nat × Ctx P :=
  (c.nsrc, { c with nsrc := c.nsrc + 1, acts := c.acts ++ [.create c.nsrc v] })

/-- Get(s) of a source (sec-get). -/
def read (c : Ctx P) (E : Env P) (i : Nat) : Val P × Ctx P :=
  (c.val E i, { c with acts := c.acts ++ [.get i] })

/-- Set(s, v) of a source (sec-set, sec-internalset): the value changes unless [[Equals]]
  (StrictEquals) finds `v` equal to the current value. -/
def write (c : Ctx P) (_E : Env P) (i : Nat) (v : Val P) : Ctx P :=
  { c with acts := c.acts ++ [.set i v] }

/-- A new object, at the next address (the allocation of an object, as by an object literal) (sec-createstateproxy). -/
def alloc (o : Obj P) (c : Ctx P) : Nat × Ctx P :=
  (c.heap.length, { c with heap := c.heap ++ [o] })

/-- The state proxy at an address, if any (sec-state-proxy-records). -/
def proxyAt (c : Ctx P) (a : Nat) : Option PRec :=
  match c.heap[a]? with
  | some (.proxy r) => some r
  | _ => none

end Ctx

/-- The first source of `k` in an ordered map of sources ([[Sources]], sec-state-proxy-records). -/
def srcOf : List (Key × Nat) → Key → Option Nat
  | [], _ => none
  | (k', s) :: l, k => if k' = k then some s else srcOf l k

/-- The JavaScript value that Get of a property source gives to the program: `undefined` for
  `~missing~` (step 5.b of sec-stateproxyget). -/
def decode : Val P → JV P
  | .js v => v
  | _ => .undef

/-- The own properties of a target (an ordinary object or array of the memory, P.[[Target]] of
  sec-state-proxy-records). -/
def tgtProps (c : Ctx P) (a : Nat) : Option (Bool × List (Key × JV P) × Nat) :=
  match c.heap[a]? with
  | some (.plain arr props len) => some (arr, props, len)
  | _ => none

/-- The first value of `k` in a list of properties (OrdinaryGetOwnProperty, ECMA-262) (sec-stateproxyget). -/
def propOf : List (Key × JV P) → Key → Option (JV P)
  | [], _ => none
  | (k', v) :: l, k => if k' = k then some v else propOf l k

/-- HasProperty(target, key) restricted to own properties (the fragment has no inherited key
  that a program uses): an own property, or `length` of an array (sec-stateproxyhas). -/
def tgtHas (c : Ctx P) (a : Nat) (k : Key) : Bool :=
  match tgtProps c a with
  | some (arr, props, _) => (propOf props k).isSome || (arr && decide (k = Key.length))
  | none => false

/-- Get(target, key) for an own property of the target (`undefined` if absent; step 4.a of
  sec-stateproxyget). -/
def tgtGet (c : Ctx P) (a : Nat) (k : Key) : JV P :=
  match tgtProps c a with
  | some (arr, props, len) =>
    if arr && decide (k = Key.length) then .prim (E.O.ofNat len) else (propOf props k).getD .undef
  | none => .undef

/-- [[OwnPropertyKeys]] of a target: the integer indices in ascending order (the `props` of an
  object of the memory are in that order), then `length` for an array, then the other keys (sec-stateproxyownkeys). -/
def tgtKeys (c : Ctx P) (a : Nat) : List Key :=
  match tgtProps c a with
  | some (arr, props, _) =>
    (props.filter (fun p => match p.1 with | .idx _ => true | .str _ => false)).map (·.1) ++
      (if arr then [Key.length] else []) ++
      (props.filter (fun p => match p.1 with | .idx _ => false | .str _ => true)).map (·.1)
  | none => []

/-- CreateStateProxy(value) (sec-createstateproxy): a new state proxy for an ordinary object or
  array, with [[Version]] a new source holding 0 (step 6) and, for an array, a new source for
  `length` (step 7); any other value (a primitive, a state proxy, a class instance, another
  object) is returned as is (steps 1, 2 and 5). The proxy is a new object (step 6), distinct
  from its target and from every other object. -/
def proxify (v : JV P) (c : Ctx P) : JV P × Ctx P :=
  match v with
  | .obj a =>
    match c.heap[a]? with
    | some (.plain arr _ len) =>
      let (ver, c) := c.newSrc (.ver 0)
      let (srcs, c) :=
        if arr then (let (ls, c) := c.newSrc (.js (.prim (E.O.ofNat len))); ([(Key.length, ls)], c))
        else ([], c)
      let (p, c) := c.alloc (.proxy ⟨a, srcs, ver, arr⟩)
      (.obj p, c)
    | _ => (v, c)
  | _ => (v, c)

/-- Appends `(k, s)` to [[Sources]] of the proxy at `p` (step 2 of sec-createpropertysource). -/
def addSource (p : Nat) (k : Key) (s : Nat) (c : Ctx P) : Ctx P :=
  match c.heap[p]? with
  | some (.proxy r) => { c with heap := c.heap.set p (.proxy { r with sources := r.sources ++ [(k, s)] }) }
  | _ => c

/-- CreatePropertySource(P, key, initial) for a key that has no source
  (sec-createpropertysource); `initial` is CreateStateProxy(Get(target, key)) if the target
  has the key, `~missing~` otherwise (step 4.a of sec-stateproxyget, step 4.a.i of
  sec-stateproxyhas). -/
def createProp (p : Nat) (r : PRec) (k : Key) (c : Ctx P) : Nat × Ctx P :=
  let (init, c) :=
    if tgtHas c r.target k then (let (x, c) := proxify E (tgtGet E c r.target k) c; (Val.js x, c))
    else (.missing, c)
  let (s, c) := c.newSrc init
  (s, addSource p k s c)

/-- StateProxyGet(P, key) (sec-stateproxyget). In the fragment, every own property of the
  target is tracked, so step 4 creates a source for every key that has none. A value that is
  not a state proxy has no property of the model (`undefined`). -/
def pget (p : Nat) (k : Key) (c : Ctx P) : JV P × Ctx P :=
  match c.proxyAt p with
  | none => (.undef, c)
  | some r =>
    let (s, c) := match srcOf r.sources k with
      | some s => (s, c)
      | none => createProp E p r k c
    let (v, c) := c.read E s
    (decode v, c)

/-- StateProxyHas(P, key) (sec-stateproxyhas); `inR` tells whether a reaction is running. -/
def phas (inR : Bool) (p : Nat) (k : Key) (c : Ctx P) : Bool × Ctx P :=
  match c.proxyAt p with
  | none => (false, c)
  | some r =>
    let s? := srcOf r.sources k
    let has := (match s? with | some s => decide ((c.val E) s ≠ Val.missing) | none => false) ||
      tgtHas c r.target k
    if s?.isSome || inR then
      let (s, c) := match s? with
        | some s => (s, c)
        | none => createProp E p r k c
      let (v, c) := c.read E s
      (if v = Val.missing then false else has, c)
    else (has, c)

/-- The integer value of the `length` source (an untracked look at its value, as steps 5.g and
  10.a.ii of sec-stateproxyset do). -/
def lenOf (σ : Nat → Val P) (ls : Nat) : Nat :=
  match σ ls with
  | .js (.prim q) => (E.O.toLength q).getD 0
  | _ => 0

/-- The next [[Version]] (step 10.b of sec-stateproxyset): the value plus one. -/
def bump : Val P → Val P
  | .ver n => .ver (n + 1)
  | _ => .ver 1

/-- One iteration of step 5.g of sec-stateproxyset: index `i` is removed. -/
def truncOne (p i : Nat) (c : Ctx P) : Ctx P :=
  match c.proxyAt p with
  | none => c
  | some r =>
    match srcOf r.sources (.idx i) with
    | some s => c.write E s .missing
    | none =>
      if tgtHas c r.target (.idx i) then
        let (s, c) := c.newSrc .missing
        addSource p (.idx i) s c
      else c

/-- Step 5.g of sec-stateproxyset, for the indices of a list in order. -/
def truncate (p : Nat) : List Nat → Ctx P → Ctx P
  | [], c => c
  | i :: is, c => truncate p is (truncOne E p i c)

/-- Whether step 5.g of sec-stateproxyset removes index `i` of the proxy at `p` (sets `removed` to
  true): its source is present and not ~missing~ (5.g.ii), or it has no source and is a property
  of the target (5.g.iii). An iteration changes only index `i`, so this is evaluated before the
  loop. -/
def idxPresent (p i : Nat) (c : Ctx P) : Bool :=
  match c.proxyAt p with
  | none => false
  | some r =>
    match srcOf r.sources (.idx i) with
    | some s => decide ((c.val E) s ≠ Val.missing)
    | none => tgtHas c r.target (.idx i)

/-- The conversion of an assigned length (steps 5.a to 5.c of sec-stateproxyset): `none` is the
  RangeError of step 5.c (or a value that is not a primitive, which the model leaves out). -/
def toLen : JV P → Option Nat
  | .prim q => E.O.toLength q
  | _ => none

/-- Steps 6 to 11 of StateProxySet (sec-stateproxyset), for a value already converted by step 5.
  Step 10.a applies only to an array index `n` (`Key.num`): at or beyond the length it extends
  the length to `n + 1`. -/
def psetTail (p : Nat) (k : Key) (v : JV P) (c : Ctx P) : Ctx P :=
  match c.proxyAt p with
  | none => c
  | some r =>
    let (s, has, c) := match srcOf r.sources k with
      | none =>
        let has := tgtHas c r.target k
        let (s, c) := c.newSrc (.js .undef)
        let c := addSource p k s c
        let (pv, c) := proxify E v c
        (s, has, c.write E s (.js pv))
      | some s =>
        let has := decide ((c.val E) s ≠ Val.missing)
        let (pv, c) := proxify E v c
        (s, has, c.write E s (.js pv))
    let _ := s
    if has then c else
      let c := match k.num E.O, srcOf r.sources Key.length with
        | some n, some ls =>
          if r.isArray && decide (n ≥ lenOf E (c.val E) ls) then c.write E ls (.js (.prim (E.O.ofNat (n + 1)))) else c
        | _, _ => c
      c.write E r.version (bump ((c.val E) r.version))

/-- StateProxySet(P, key, value) (sec-stateproxyset), outside any reaction (CheckMutation of
  step 1 does not throw). `none` is the RangeError of step 5.c. -/
def pset (p : Nat) (k : Key) (v : JV P) (c : Ctx P) : Option (Ctx P) :=
  match c.proxyAt p with
  | none => some c
  | some r =>
    if r.isArray && decide (k = Key.length) then
      match toLen E v, srcOf r.sources Key.length with
      | some n, some ls =>
        let old := lenOf E (c.val E) ls
        let removed := (List.range' n (old - n)).any (fun i => idxPresent E p i c)
        let c := truncate E p (List.range' n (old - n)) c
        -- step 5.h: a truncation that removed an index increments [[Version]]
        let c := if removed then c.write E r.version (bump ((c.val E) r.version)) else c
        some (psetTail E p k (.prim (E.O.ofNat n)) c)
      | _, _ => none
    else some (psetTail E p k v c)

/-- StateProxyDelete(P, key) (sec-stateproxydelete). -/
def pdelete (p : Nat) (k : Key) (c : Ctx P) : Ctx P :=
  match c.proxyAt p with
  | none => c
  | some r =>
    match srcOf r.sources k with
    | none =>
      if tgtHas c r.target k then
        let (s, c) := c.newSrc .missing
        let c := addSource p k s c
        c.write E r.version (bump ((c.val E) r.version))
      else c
    | some s =>
      let c := c.write E s .missing
      c.write E r.version (bump ((c.val E) r.version))

/-- StateProxyOwnKeys(P) (sec-stateproxyownkeys): a Get of [[Version]], then the keys of the
  target that are not removed, in the target's order, then the keys of [[Sources]] that are
  present and not own keys of the target, in the order of [[Sources]]. -/
def pownKeys (p : Nat) (c : Ctx P) : List Key × Ctx P :=
  match c.proxyAt p with
  | none => ([], c)
  | some r =>
    let (_, c) := c.read E r.version
    let tk := (tgtKeys c r.target).filter (fun k => match srcOf r.sources k with
      | none => true
      | some s => decide ((c.val E) s ≠ Val.missing))
    let added := (r.sources.filter (fun ks => decide ((c.val E) ks.2 ≠ Val.missing) && !tgtHas c r.target ks.1)).map (·.1)
    (tk ++ added, c)

/-- `Object.keys(P)` in a reaction (`inR`) or not: [[OwnPropertyKeys]], then, for each key,
  [[GetOwnProperty]] (sec-stateproxygetownproperty: StateProxyHas, then Get of the source if
  there is one), keeping the enumerable ones (all but `length` of an array). -/
def pkeys (inR : Bool) (p : Nat) (c : Ctx P) : List Key × Ctx P :=
  let (ks, c) := pownKeys E p c
  let isArr := match c.proxyAt p with | some r => r.isArray | none => false
  ks.foldl (fun (acc : List Key × Ctx P) k =>
    let (out, c) := acc
    let (_, c) := phas E inR p k c
    match c.proxyAt p with
    | none => (out, c)
    | some r =>
      match srcOf r.sources k with
      | some s =>
        let (v, c) := c.read E s
        if v = Val.missing then (out, c)
        else if isArr && decide (k = Key.length) then (out, c) else (out ++ [k], c)
      | none => if isArr && decide (k = Key.length) then (out, c) else (out ++ [k], c)) ([], c)

/-- `Array.prototype.push(v)` on an array proxy (ECMA-262): Get of `length`, Set of the index
  `length`, Set of `length` to `length + 1`. -/
def ppush (p : Nat) (v : JV P) (c : Ctx P) : Option (Ctx P) :=
  let (l, c) := pget E p Key.length c
  match l with
  | .prim q =>
    match E.O.toLength q with
    | some n => (pset E p (.idx n) v c).bind (pset E p Key.length (.prim (E.O.ofNat (n + 1))))
    | none => none
  | _ => none

/-- `Array.prototype.pop()` on an array proxy (ECMA-262): Get of `length`; if it is 0, Set of
  `length` to 0; otherwise Get of the last index, DeletePropertyOrThrow of it, and Set of
  `length` to the index. -/
def ppop (p : Nat) (c : Ctx P) : Option (Ctx P) :=
  let (l, c) := pget E p Key.length c
  match l with
  | .prim q =>
    match E.O.toLength q with
    | some 0 => pset E p Key.length (.prim (E.O.ofNat 0)) c
    | some (n + 1) =>
      let (_, c) := pget E p (.idx n) c
      let c := pdelete E p (.idx n) c
      pset E p Key.length (.prim (E.O.ofNat n)) c
    | none => none
  | _ => none

/-! ### Class instances with state fields (sec-state-fields-runtime-client) -/

/-- A new instance whose state fields are initialized in order (step 1 of
  sec-state-fields-runtime-client): each gets a new source whose value is the initial value,
  passed through CreateStateProxy for a `$state` field (`raw` false). -/
def newInst (fields : List (String × Bool × JV P)) (c : Ctx P) : Nat × Ctx P :=
  let (fs, c) := fields.foldl (fun (acc : List (String × Nat × Bool) × Ctx P) f =>
    let (fs, c) := acc
    let (v, c) := if f.2.1 then (f.2.2, c) else proxify E f.2.2 c
    let (s, c) := c.newSrc (.js v)
    (fs ++ [(f.1, s, f.2.1)], c)) ([], c)
  c.alloc (.inst fs)

/-- The field of an instance, by name (sec-state-fields-runtime-client). -/
def fieldOf : List (String × Nat × Bool) → String → Option (Nat × Bool)
  | [], _ => none
  | (n, s, r) :: l, m => if n = m then some (s, r) else fieldOf l m

/-- The getter of a state field (steps 2 and 3 of sec-state-fields-runtime-client): Get of the
  source of the instance. -/
def fget (a : Nat) (f : String) (c : Ctx P) : JV P × Ctx P :=
  match c.heap[a]? with
  | some (.inst fs) =>
    match fieldOf fs f with
    | some (s, _) => let (v, c) := c.read E s; (decode v, c)
    | none => (.undef, c)
  | _ => (.undef, c)

/-- The setter of a state field: Set(s, CreateStateProxy(v)) for a `$state` field, Set(s, v) for
  a `$state.raw` field (step 3 of sec-state-fields-runtime-client). -/
def fieldSet (a : Nat) (f : String) (v : JV P) (c : Ctx P) : Ctx P :=
  match c.heap[a]? with
  | some (.inst fs) =>
    match fieldOf fs f with
    | some (s, raw) =>
      let (pv, c) := if raw then (v, c) else proxify E v c
      c.write E s (.js pv)
    | none => c
  | _ => c

/-! ### `$state.snapshot` (sec-snapshot, sec-snapshot-clone) -/

/-- Clone(value, cloned, ...) (sec-snapshot-clone) on the fragment: a state proxy or an
  ordinary object or array is copied into a new ordinary object or array, reading the proxy's
  properties through its internal methods (so a reaction depends on them,
  state.snapshot.tracking); an object reached again yields its copy (`cloned`, step 1.a); an
  opaque object is copied if it is cloneable (step 3) and returned as is otherwise, with its
  path recorded (step 4, `uncloned`, here a count); a class instance is structured-cloned into an
  empty ordinary object (its state fields are accessors of the prototype, not own properties,
  state.field.accessor), and, as structured cloning is not recorded in `cloned`, each occurrence
  of the instance gets its own copy (step 3). `fuel` bounds the depth; a depth beyond it gives
  `undefined`. -/
def clone (inR : Bool) : Nat → JV P → List (Nat × Nat) × Nat × Ctx P → JV P × (List (Nat × Nat) × Nat × Ctx P)
  | 0, _, st => (.undef, st)
  | fuel + 1, v, (cl, unc, c) =>
    match v with
    | .obj a =>
      match cl.lookup a with
      | some b => (.obj b, (cl, unc, c))
      | none =>
        match c.heap[a]? with
        | some (.proxy r) =>
          let (b, c) := c.alloc (.plain r.isArray [] 0)
          let cl := (a, b) :: cl
          if r.isArray then
            let (l, c) := pget E a Key.length c
            let n := match l with | .prim q => (E.O.toLength q).getD 0 | _ => 0
            let (props, st) := (List.range n).foldl (fun (acc : List (Key × JV P) × (List (Nat × Nat) × Nat × Ctx P)) i =>
              let (props, (cl, unc, c)) := acc
              let (h, c) := phas E inR a (.idx i) c
              if h then
                let (x, c) := pget E a (.idx i) c
                let (y, st) := clone inR fuel x (cl, unc, c)
                (props ++ [(.idx i, y)], st)
              else (props, (cl, unc, c))) ([], (cl, unc, c))
            let (cl, unc, c) := st
            (.obj b, (cl, unc, { c with heap := c.heap.set b (.plain true props n) }))
          else
            let (ks, c) := pkeys E inR a c
            let (props, st) := ks.foldl (fun (acc : List (Key × JV P) × (List (Nat × Nat) × Nat × Ctx P)) k =>
              let (props, (cl, unc, c)) := acc
              let (x, c) := pget E a k c
              let (y, st) := clone inR fuel x (cl, unc, c)
              (props ++ [(k, y)], st)) ([], (cl, unc, c))
            let (cl, unc, c) := st
            (.obj b, (cl, unc, { c with heap := c.heap.set b (.plain false props 0) }))
        | some (.plain arr props len) =>
          let (b, c) := c.alloc (.plain arr [] len)
          let cl := (a, b) :: cl
          let (props', st) := props.foldl (fun (acc : List (Key × JV P) × (List (Nat × Nat) × Nat × Ctx P)) kv =>
            let (props', st) := acc
            let (y, st) := clone inR fuel kv.2 st
            (props' ++ [(kv.1, y)], st)) ([], (cl, unc, c))
          let (cl, unc, c) := st
          (.obj b, (cl, unc, { c with heap := c.heap.set b (.plain arr props' len) }))
        | some (.inst _) =>
          let (b, c) := c.alloc (.plain false [] 0)
          (.obj b, (cl, unc, c))
        | some (.other true) =>
          let (b, c) := c.alloc (.other true)
          (.obj b, (cl, unc, c))
        | some (.other false) => (v, (cl, unc + 1, c))
        | none => (v, (cl, unc, c))
    | _ => (v, (cl, unc, c))

/-- Snapshot(value, warn) (sec-snapshot): the copy, and whether a warning
  `state_snapshot_uncloneable` is emitted (`warn` and something was not cloned, step 3). The
  fuel is the number of objects of the memory plus one, which bounds the depth of the copy of
  the objects present (each is copied at most once). -/
def snapshot (inR warn : Bool) (v : JV P) (c : Ctx P) : (JV P × Bool) × Ctx P :=
  let (y, (_, unc, c)) := clone E inR (c.heap.length + 1) v ([], 0, c)
  ((y, warn && decide (unc ≠ 0)), c)

end SvelteReactivity.Values
