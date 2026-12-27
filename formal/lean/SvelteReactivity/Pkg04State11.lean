/-
  Annex D.1, package 04-state-11 (sec-state-snapshot): `$state.snapshot`, over the machine with state proxies of `StateExt*.lean` and the objects of
  `Pkg04State07.lean`, which are described by their structure (`Heap`).

  * `Side`, `Slot`: what Clone uses of an object beyond `Heap`: its internal slots ([[MapData]], [[SetData]], [[DateValue]], the slots of a typed array or an error), its own iterator and
    `getTime`, the prototypes %Map.prototype%, %Set.prototype%, %Date.prototype% and %EventTarget.prototype%, and the code of the function objects.
  * `instOf`: OrdinaryHasInstance, by the prototype chain of the value (req state.snapshot.map-set-detection).
  * `clone`: Clone (sec-snapshot-clone), step by step. The copies are the nodes (`Nd`) of a list of their own while the copy is made, and become objects of the memory at the end (`commit`), so no
    function that Clone calls can see or change them, and no copy can be taken for an original.
  * `serial`: StructuredSerializeInternal followed by StructuredDeserialize (HTML 2.7), for primitives, ordinary objects, arrays, Maps, Sets and Dates; the clone of an object with other internal slots
    is another object of the same description (`Side.twin`).
  * `snapshot`, `snapshotCall`: Snapshot (sec-snapshot), and the evaluation of `$state.snapshot(e)` (sec-state-snapshot-runtime), whose `warn` depends on development mode and on `svelte-ignore`.
  * `Stm`, `evalStm`: the programs that the command runs.

  Simplifications: `uncloned` is a list of the values instead of their paths (which are only used for the text of the warning); the depth of the calls is bounded, and a deeper value throws a RangeError, as
  an implementation does when its stack is full; the iterator of a Map or Set that has its own `[Symbol.iterator]` gives all its items at once; a class instance has no private state; an object that
  structured cloning gives has the objects of `Side.twin` for what is outside the model.

  Clause references: sec-state-snapshot, sec-state-snapshot-runtime, sec-snapshot, sec-snapshot-clone, sec-svelte-ignore, sec-svelteignorecodes.
-/
import SvelteStatic.Checks
import SvelteReactivity.Pkg04State07Kinds
import SvelteReactivity.Pkg06Props08

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

variable {P : Type}

/-! ### Objects -/

/-- The internal slots of an object that Clone distinguishes (ECMA-262 21.4, 24.1, 24.2; HTML 2.7.3): none; the time value of a Date; that of a `SvelteDate`, which is the value of the source `s`
  (sec-sveltedate); the entries of a Map; the elements of a Set; the slots of a typed array, an error or another serializable object; those of a platform object that is not serializable. -/
inductive Slot (P : Type) where
  | none
  | date (t : P)
  | sdate (s : Nat)
  | map (l : List (XJ P × XJ P))
  | set (l : List (XJ P))
  | blob
  | closed

/-- What Clone uses of the objects outside the runtime beyond `Heap` (sec-snapshot-clone):
  * `slot a`: the internal slots;
  * `mapP`, `setP`, `dateP`, `evtP`: the addresses of %Map.prototype%, %Set.prototype%, %Date.prototype% and %EventTarget.prototype% of the realm of the runtime;
  * `iter a`: the function that the object has as `[Symbol.iterator]` instead of the built-in one of its prototype (a subclass, for example `SvelteMap`); it returns its items as an array (key and value
    alternate for a Map);
  * `getTime a`: the same for `getTime`;
  * `code a`: the function that the function object `a` runs (`Env.fns`);
  * `twin a n`: the object that the structured clone of the object `a` is, when it is the `n`-th object of the memory. -/
structure Side (P : Type) where
  slot : Nat → Slot P
  mapP : Nat
  setP : Nat
  dateP : Nat
  evtP : Nat
  iter : Nat → Option Nat
  getTime : Nat → Option Nat
  code : Nat → Nat
  twin : Nat → Nat → Nat

/-- The context of a program: the environment, the objects outside the runtime, and the depth of the call stack. -/
structure Ctx (P : Type) where
  E : Env P
  K : Heap P
  S : Side P
  fuel : Nat

/-- The key `toJSON`. -/
abbrev PKey.toJSON : PKey := .str "toJSON"

/-! ### New Maps, Sets and Dates of the memory

`HObj.mapOf`, `HObj.setOf` and `HObj.dateOf` refer to an ordinary array of the memory, which nothing else refers to: the content of the internal slot. -/

/-- The content of an internal slot. -/
def pack (l : List (XJ P)) : HObj P := .ord true (l.zipIdx.map (fun q => (.idx q.2, q.1))) l.length

/-- The values of such an array. -/
def unpack (os : List (HObj P)) (d : Nat) : Option (List (XJ P)) :=
  match os[d]? with
  | some (.ord _ ps _) => some (ps.map (·.2))
  | _ => none

/-- Entries as a list in which key and value alternate. -/
def flat {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: l => a :: b :: flat l

/-- The entries of such a list. -/
def pairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

/-- The [[MapData]] of a Map of the memory. -/
def mapData (os : List (HObj P)) : XJ P → Option (List (XJ P × XJ P))
  | .ho i => match os[i]? with
    | some (.mapOf (.ho d)) => (unpack os d).map pairs
    | _ => none
  | _ => none

/-- The [[SetData]] of a Set of the memory. -/
def setData (os : List (HObj P)) : XJ P → Option (List (XJ P))
  | .ho i => match os[i]? with
    | some (.setOf (.ho d)) => unpack os d
    | _ => none
  | _ => none

/-- The [[DateValue]] of a Date of the memory. -/
def dateData (os : List (HObj P)) : XJ P → Option (XJ P)
  | .ho i => match os[i]? with
    | some (.dateOf d) => (unpack os d).bind (·.head?)
    | _ => none
  | _ => none

/-! ### The steps of Clone -/

/-- A copy that Clone makes (sec-snapshot-clone): one whose properties are still being copied; an array or plain object; a Map, a Set, a Date; the structured clone of the object `a` with other
  internal slots. -/
inductive Nd (P : Type) where
  | «open»
  | ord (arr : Bool) (props : List (PKey × CV P)) (len : Nat)
  | map (l : List (CV P × CV P))
  | set (l : List (CV P))
  | date (t : XJ P)
  | host (a : Nat)

/-- What Clone threads through: `cloned`, the copies, and `uncloned`, the values that could not be cloned. -/
structure CSt (P : Type) where
  cl : List (XJ P × CV P)
  ns : List (Nd P)
  unc : List (XJ P)

section steps
variable [DecidableEq P] (C : Ctx P)

/-- [[GetPrototypeOf]] of a value (`none`: null, or no object). -/
def protoOf (h : H P) : XJ P → Option (XJ P)
  | .ho i => match h.objs[i]? with
    | some (.mapOf _) => some (.ext C.S.mapP)
    | some (.setOf _) => some (.ext C.S.setP)
    | some (.dateOf _) => some (.ext C.S.dateP)
    | _ => C.K.getProto h (.ho i)
  | v => C.K.getProto h v

/-- Whether `p` is the object `b` or on its prototype chain. -/
def up (K : Heap P) (p b : Nat) : Bool :=
  b == p || match K.proto b with
    | some (.ext c) => if _h : c < b then up K p c else false
    | _ => false
termination_by b

/-- OrdinaryHasInstance (ECMA-262 7.3.21) for a constructor whose `prototype` is the object `p` (`value instanceof Map`): `p` is on the prototype chain of the value. The prototype chain of a state proxy
  ends with %Object.prototype%. -/
def instOf (h : H P) (p : Nat) (v : XJ P) : Bool :=
  match protoOf C h v with
  | some (.ext b) => up C.K p b
  | _ => false

/-- Whether a value refers to an object that exists: the number of a state proxy or of an object of the memory is the number of one, and so is that of the target of a proxy. No program has other values. -/
def real (h : H P) (v : XJ P) : Bool :=
  match C.K.base v with
  | .prx i => match prxAt h i with
    | some r => match C.K.base r.target with | .ho j => decide (j < h.objs.length) | _ => true
    | none => false
  | .ho j => decide (j < h.objs.length)
  | _ => true

/-- Whether the object has a [[DateValue]] internal slot (step 1.f): the built-in `getTime` throws a `TypeError` for another object, and structured cloning gives a new Date only for such an object. -/
def hasDate (h : H P) : XJ P → Bool
  | .ext a => match (C.K a).pxy, C.S.slot a with
    | none, .date _ => true
    | none, .sdate _ => true
    | _, _ => false
  | .ho i => match h.objs[i]? with | some (.dateOf _) => true | _ => false
  | _ => false

/-- The step of Clone that applies to a value that is not in `cloned`. -/
inductive Cls where
  | map | set | array | plain | date | nodate | rest | void
  deriving DecidableEq, Repr

/-- Steps 1.b to 1.f of sec-snapshot-clone, in their order. `date`: step 1.f for an object with a [[DateValue]]; `nodate`: step 1.f for another object, for example `Object.create(Date.prototype)`. `rest`: steps 1.g to 5, and steps 2 to 5 for a
  function, to which step 1 does not apply (`jsonOf`). `void`: a number that refers to no object, which is no value of ECMAScript. -/
def cls (h : H P) (v : XJ P) : Cls :=
  if isObj v = false then .rest
  else if real C h v = false then .void
  else if callable C.K v = true then .rest
  else if instOf C h C.S.mapP v then .map
  else if instOf C h C.S.setP v then .set
  else if C.K.isArray h v then .array
  else if protoOf C h v = some (.ext 0) then .plain
  else if instOf C h C.S.dateP v then (if hasDate C h v then .date else .nodate)
  else .rest

/-- The items of the built-in iterator of a Map or Set: the content of its internal slot, `none` for another object. -/
def slotItems (map : Bool) (h : H P) : XJ P → Option (List (XJ P))
  | .ext a => match (C.K a).pxy, C.S.slot a, map with
    | none, .map l, true => some (flat l)
    | none, .set l, false => some l
    | _, _, _ => none
  | v => if map then (mapData h.objs v).map flat else setData h.objs v

/-- The function that the object has instead of a built-in method. -/
def ownOf (t : Nat → Option Nat) : XJ P → Option Nat
  | .ext a => t a
  | _ => none

/-- The items of an array that a function returned. -/
def itemsOf (h : H P) : XJ P → List (XJ P)
  | .ho i => (unpack h.objs i).getD []
  | _ => []

/-- The iteration of `new Map(value)` and `new Set(value)` (ECMA-262 24.1.1.1, 24.2.1.1): the items of the iterator of the value. The built-in iterator throws a `TypeError` for an object that has not the
  internal slot (24.1.3.4, 24.2.3.5). -/
def iterate (map : Bool) (v : XJ P) : M P (List (XJ P)) := fun h =>
  match ownOf C.S.iter v with
  | some f => M.bind (C.E.fns f v []) (fun r h' => .ret (.ok (itemsOf h' r) h')) h
  | none => match slotItems C map h v with
    | some l => M.pure l h
    | none => M.throw .typeError h

/-- SameValueZero (ECMA-262 7.2.10). -/
def svz (O : POracle P) (a b : XJ P) : Bool := sameValue C.E a b || xjEq O a b

/-- `Map.prototype.set` on the entries (ECMA-262 24.1.3.9). -/
def putEntry (k v : XJ P) : List (XJ P × XJ P) → List (XJ P × XJ P)
  | [] => [(k, v)]
  | (k', v') :: l => if svz C C.E.O k' k then (k', v) :: l else (k', v') :: putEntry k v l

/-- The entries of `new Map(items)`. -/
def buildMap (l : List (XJ P × XJ P)) : List (XJ P × XJ P) := l.foldl (fun acc e => putEntry C e.1 e.2 acc) []

/-- The elements of `new Set(items)` (ECMA-262 24.2.3.1). -/
def buildSet (l : List (XJ P)) : List (XJ P) := l.foldl (fun acc x => if acc.any (fun y => svz C C.E.O y x) then acc else acc ++ [x]) []

/-- `new Map(value)`: the entries of the new Map (step 1.b). -/
def newMap (v : XJ P) : M P (List (XJ P × XJ P)) := M.bind (iterate C true v) (fun l => M.pure (buildMap C (pairs l)))

/-- `new Set(value)`: the elements of the new Set (step 1.c). -/
def newSet (v : XJ P) : M P (List (XJ P)) := M.bind (iterate C false v) (fun l => M.pure (buildSet C l))

/-- The [[DateValue]] of a Date. That of a `SvelteDate` is read without a dependency. -/
def dateValue (v : XJ P) : M P (XJ P) := fun h =>
  match v with
  | .ext a => match C.S.slot a with
    | .date t => M.pure (.prim t) h
    | .sdate s => M.bind (M.peekS s) (fun x => M.pure (decode x)) h
    | _ => M.pure .undef h
  | v => M.pure ((dateData h.objs v).getD .undef) h

/-- Invoke(value, "getTime") of a Date (step 1.f): its own method, or that of `SvelteDate`, which reads the source (sec-sveltedate), or the built-in one. -/
def getTime (v : XJ P) : M P Unit :=
  match ownOf C.S.getTime v with
  | some f => M.bind (C.E.fns f v []) (fun _ => M.pure ())
  | none => match v with
    | .ext a => match C.S.slot a with
      | .sdate s => M.bind (M.getS s) (fun _ => M.pure ())
      | _ => M.pure ()
    | _ => M.pure ()

/-- Step 1.f for an object with a [[DateValue]]: the time value of the new Date, which structured cloning reads after `getTime` returned. -/
def newDate (v : XJ P) : M P (XJ P) := M.bind (getTime C v) (fun _ => dateValue C v)

/-- Invoke(value, "getTime") of an object without a [[DateValue]] (step 1.f): its own method, or the built-in one, which throws a `TypeError` (ECMA-262 21.4.4.10). -/
def noDate (v : XJ P) : M P Unit :=
  match ownOf C.S.getTime v with
  | some f => M.bind (C.E.fns f v []) (fun _ => M.pure ())
  | none => M.throw .typeError

/-- Call(f, this) for a function without arguments. -/
def callFn (f this : XJ P) : M P (XJ P) :=
  match f with
  | .ext a => if C.K.call a then C.E.fns (C.S.code a) this [] else M.throw .typeError
  | _ => M.throw .typeError

/-- Step 1.g: the value that `toJSON()` returns, or `none` if the value is a function or no object, to which step 1 does not apply, or has no callable `toJSON` property. The property is read to test it and again to call it (Invoke). -/
def jsonOf (v : XJ P) : M P (Option (XJ P)) :=
  if isObj v && !callable C.K v then M.bind (vGet C.E v PKey.toJSON) (fun f =>
    if callable C.K f then M.bind (vGet C.E v PKey.toJSON) (fun g => M.bind (callFn C g v) (fun r => M.pure (some r)))
    else M.pure none)
  else M.pure none

/-! ### Structured cloning -/

/-- The case of StructuredSerializeInternal for an object (HTML 2.7.3): a state proxy, another Proxy object, a function and a platform object that is not serializable cannot be cloned. -/
inductive Shape (P : Type) where
  | bad | date | blob (a : Nat) | map (l : List (XJ P × XJ P)) | set (l : List (XJ P)) | ord (arr : Bool)

/-- The case for the object `v`. -/
def shape (h : H P) : XJ P → Shape P
  | .ext a => if (C.K a).pxy.isSome || C.K.call a then .bad else
    match C.S.slot a with
    | .none => .ord (C.K a).arr
    | .date _ | .sdate _ => .date
    | .map l => .map l
    | .set l => .set l
    | .blob => .blob a
    | .closed => .bad
  | .ho i => match h.objs[i]? with
    | some (.ord arr _ _) => .ord arr
    | some (.dateOf _) => .date
    | some (.mapOf _) => match mapData h.objs (.ho i) with | some l => .map l | none => .bad
    | some (.setOf _) => match setData h.objs (.ho i) with | some l => .set l | none => .bad
    | none => .bad
  | _ => .bad

/-- `try { m } catch {}`: `none` for an exception. -/
def attempt {α : Type} (m : M P α) : M P (Option α) := fun h => (m h).bind (fun r => match r with
  | .ok a h' => .ret (.ok (some a) h')
  | .err _ h' => .ret (.ok none h'))

/-- What structured cloning threads through: `memory`, and the new objects, whose numbers start at a base. -/
abbrev SSt (P : Type) : Type := List (XJ P × CV P) × List (Nd P)

/-- The clones of a list of values, in order; `none` if one of them cannot be cloned. -/
def serList (rc : XJ P → SSt P → M P (Option (CV P × SSt P))) : List (XJ P) → SSt P → M P (Option (List (CV P) × SSt P))
  | [], st => M.pure (some ([], st))
  | x :: xs, st => M.bind (rc x st) (fun r => match r with
      | none => M.pure none
      | some q => M.bind (serList rc xs q.2) (fun r => match r with
          | none => M.pure none
          | some q' => M.pure (some (q.1 :: q'.1, q'.2))))

/-- The clones of the values of the properties `ks` of `v`: [[Get]] of each, which can throw. -/
def serKeys (rc : XJ P → SSt P → M P (Option (CV P × SSt P))) (v : XJ P) : List PKey → SSt P → M P (Option (List (PKey × CV P) × SSt P))
  | [], st => M.pure (some ([], st))
  | k :: ks, st => M.bind (attempt (vGet C.E v k)) (fun x => match x with
      | none => M.pure none
      | some x => M.bind (rc x st) (fun r => match r with
          | none => M.pure none
          | some q => M.bind (serKeys rc v ks q.2) (fun r => match r with
              | none => M.pure none
              | some q' => M.pure (some ((k, q.1) :: q'.1, q'.2)))))

/-- The length of the clone of an object: that of the array; it is not used for another object. -/
def lenOf (arr : Bool) (v : XJ P) : M P Nat := if arr then M.bind (vGet C.E v PKey.length) (fun n => M.pure (lenJ C.E n)) else M.pure 0

/-- StructuredSerializeInternal and StructuredDeserialize (HTML 2.7.3, 2.7.6): the clone of a value, or `none` for an exception. The new objects have the numbers from `base` on. -/
def serial (base : Nat) : Nat → XJ P → SSt P → M P (Option (CV P × SSt P))
  | 0, _, _ => M.throw .rangeError
  | fuel + 1, v, st => fun h =>
    match v with
    | .undef => M.pure (some (.val .undef, st)) h
    | .prim p => (if C.E.O.isSymbol p then M.pure none else M.pure (some (.val (.prim p), st))) h
    | _ =>
      match seen st.1 v with
      | some c => M.pure (some (c, st)) h
      | none =>
        let j := base + st.2.length
        let st1 : SSt P := ((v, .node j) :: st.1, st.2 ++ [.open])
        match shape C h v with
        | .bad => M.pure none h
        | .date => M.bind (dateValue C v) (fun t => M.pure (some (.node j, (st1.1, st.2 ++ [.date t])))) h
        | .blob a => M.pure (some (.node j, (st1.1, st.2 ++ [.host a]))) h
        | .map l => M.bind (serList (serial base fuel) (flat l) st1) (fun r => match r with
            | none => M.pure none
            | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.map (pairs q.1)))))) h
        | .set l => M.bind (serList (serial base fuel) l st1) (fun r => match r with
            | none => M.pure none
            | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.set q.1))))) h
        | .ord arr => M.bind (lenOf C arr v) (fun n => M.bind (vKeys C.E v) (fun ks =>
            M.bind (serKeys C (serial base fuel) v ks st1) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.ord arr q.1 n))))))) h

/-- StructuredClone(value) (step 3): the clone and the objects that it consists of, whose numbers start at `base`; `none` if the algorithm throws. -/
def structured (base fuel : Nat) (v : XJ P) : M P (Option (CV P × List (Nd P))) :=
  M.bind (serial C base fuel v ([], [])) (fun r => M.pure (r.map (fun q => (q.1, q.2.2))))

/-! ### Clone and Snapshot -/

/-- Step 1.d.iii for a list of indices. `rc` is Clone. -/
def cloneIdx (rc : XJ P → CSt P → M P (CV P × CSt P)) (v : XJ P) : List Nat → CSt P → M P (List (PKey × CV P) × CSt P)
  | [], st => M.pure ([], st)
  | n :: ns, st => M.bind (vHas C.E v (.idx n)) (fun b =>
      if b then M.bind (vGet C.E v (.idx n)) (fun x => M.bind (rc x st) (fun r =>
        M.bind (cloneIdx rc v ns r.2) (fun q => M.pure ((.idx n, r.1) :: q.1, q.2))))
      else cloneIdx rc v ns st)

/-- Step 1.e.iii for a list of keys. -/
def cloneKeys (rc : XJ P → CSt P → M P (CV P × CSt P)) (v : XJ P) : List PKey → CSt P → M P (List (PKey × CV P) × CSt P)
  | [], st => M.pure ([], st)
  | k :: ks, st => M.bind (vGet C.E v k) (fun x => M.bind (rc x st) (fun r =>
      M.bind (cloneKeys rc v ks r.2) (fun q => M.pure ((k, r.1) :: q.1, q.2))))

/-- The entries that steps 1.d.ii and 1.e.ii add to `cloned`: `value → copy`, and `original → copy` if `original` is not null. -/
def addCl (v : XJ P) (orig : Option (XJ P)) (c : CV P) (cl : List (XJ P × CV P)) : List (XJ P × CV P) :=
  match orig with
  | none => (v, c) :: cl
  | some o => (v, c) :: (o, c) :: cl

/-- Clone(value, cloned, path, uncloned, original) (sec-snapshot-clone). Step 1.a is written for every object: a function has no entry in `cloned` (`not_cached`). The exception of step 1.f for an object that is no Date and cannot be
  structured-cloned (a `DataCloneError`, which this model does not tell from a `TypeError`) propagates. -/
def clone : Nat → XJ P → Option (XJ P) → CSt P → M P (CV P × CSt P)
  | 0, _, _, _ => M.throw .rangeError
  | fuel + 1, v, orig, st => fun h =>
    match (if isObj v then seen st.cl v else none) with
    | some c => M.pure (c, st) h
    | none =>
      let j := st.ns.length
      let st1 : CSt P := { st with cl := addCl v orig (.node j) st.cl, ns := st.ns ++ [.open] }
      match cls C h v with
      | .map => M.bind (newMap C v) (fun l => M.pure (.node j, { st with ns := st.ns ++ [.map (l.map (fun e => (.val e.1, .val e.2)))] })) h
      | .set => M.bind (newSet C v) (fun l => M.pure (.node j, { st with ns := st.ns ++ [.set (l.map .val)] })) h
      | .array => M.bind (vGet C.E v PKey.length) (fun l =>
          M.bind (cloneIdx C (fun x st => clone fuel x none st) v (List.range (lenJ C.E l)) st1) (fun q =>
            M.pure (.node j, { q.2 with ns := lset q.2.ns j (.ord true q.1 (lenJ C.E l)) }))) h
      | .plain => M.bind (vKeys C.E v) (fun ks =>
          M.bind (cloneKeys C (fun x st => clone fuel x none st) v ks st1) (fun q =>
            M.pure (.node j, { q.2 with ns := lset q.2.ns j (.ord false q.1 0) }))) h
      | .date => M.bind (newDate C v) (fun t => M.pure (.node j, { st with ns := st.ns ++ [.date t] })) h
      | .nodate => M.bind (noDate C v) (fun _ => M.bind (structured C j fuel v) (fun r => match r with
          | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
          | none => M.throw .typeError)) h
      | .void => M.throw .typeError h
      | .rest => M.bind (jsonOf C v) (fun r => match r with
          | some x => clone fuel x (some v) st
          | none => fun h =>
            if instOf C h C.S.evtP v then M.pure (.val v, st) h
            else M.bind (structured C j fuel v) (fun r => match r with
              | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
              | none => M.pure (.val v, { st with unc := st.unc ++ [v] })) h) h

/-- The value of the program that a value of a copy is, when the copies are the objects from `base` on. -/
def out (base : Nat) (ns : List (Nd P)) : CV P → XJ P
  | .val x => x
  | .node j => match ns[j]? with
    | some (.host a) => .ext (C.S.twin a (base + j))
    | _ => .ho (base + j)

/-- The object of the memory that the copy number `j` of `n` is; the contents of internal slots come after the copies. -/
def Nd.obj (base n : Nat) (ns : List (Nd P)) (j : Nat) : Nd P → HObj P
  | .ord arr ps len => .ord arr (ps.map (fun q => (q.1, out C base ns q.2))) len
  | .map _ => .mapOf (.ho (base + n + j))
  | .set _ => .setOf (.ho (base + n + j))
  | .date _ => .dateOf (base + n + j)
  | _ => .ord false [] 0

/-- The content of the internal slot of a copy. -/
def Nd.data (base : Nat) (ns : List (Nd P)) : Nd P → HObj P
  | .map l => pack (flat (l.map (fun e => (out C base ns e.1, out C base ns e.2))))
  | .set l => pack (l.map (out C base ns))
  | .date t => pack [t]
  | _ => pack []

/-- The memory with the copies as new objects. -/
def commit (ns : List (Nd P)) (os : List (HObj P)) : List (HObj P) :=
  os ++ (ns.mapIdx (fun j nd => nd.obj C os.length ns.length ns j) ++ ns.map (Nd.data C os.length ns))

/-- The code of the warning (Annex C). -/
def uncloneable : String := "state_snapshot_uncloneable"

/-- Snapshot(value, warn) (sec-snapshot). -/
def snapshot (warn : Bool) (v : XJ P) : M P (XJ P) :=
  M.bind (clone C C.fuel v none ⟨[], [], []⟩) (fun q h => .ret (.ok (out C h.objs.length q.2.ns q.1)
    { h with objs := commit C q.2.ns h.objs, warns := h.warns ++ (if warn = true ∧ q.2.unc ≠ [] then [uncloneable] else []) }))

/-- The evaluation of `$state.snapshot(e)` for the value of `e` (sec-state-snapshot-runtime): `warn` is true in development mode unless a `svelte-ignore` comment with the code covers the call; `ign` are the
  ignored codes at the call. -/
def snapshotCall (ign : List String) (v : XJ P) : M P (XJ P) := snapshot C (C.E.dev && !(ign.contains uncloneable)) v

/-! ### Programs -/

variable (J : Js P)

/-- Statements: those of `Pkg04State07.Sm`; `const x = new Map([[e, e]...])`, `new Set([e...])`; `const x = $state.snapshot(e)`; the value of `e` printed with its structure, in which the
  values of the named expressions are printed as their names; a statement after a comment, a block, and a statement in `try` that prints the exception. -/
inductive Stm (P : Type) where
  | base (s : Sm P)
  | newMap (x : Nat) (l : List (Ex P × Ex P))
  | newSet (x : Nat) (l : List (Ex P))
  | snap (x : Nat) (e : Ex P)
  | dump (e : Ex P) (known : List (String × Ex P))
  | comment (text : String) (s : Stm P)
  | skip
  | seq (a b : Stm P)
  | attempt (s : Stm P)

/-- The evaluation of expressions, in order. -/
def evalL (ρ : Bds P) : List (Ex P) → M P (List (XJ P))
  | [] => M.pure []
  | e :: es => M.bind (evalE C.E C.K J ρ e) (fun v => M.bind (evalL ρ es) (fun vs => M.pure (v :: vs)))

/-- The codes that a comment ignores in runes mode (SvelteIgnoreCodes, sec-svelteignorecodes). -/
def commentCodes (text : String) : List String := if SvelteStatic.isIgnoreComment text then SvelteStatic.Ctx.ignoreCodes true text else []

/-- The evaluation of a statement: the bindings after it. `ign` are the codes that the `svelte-ignore` comments before the statement and the statements around it ignore (sec-svelte-ignore-scope).
  `print` prints a value of the memory with its structure. -/
def evalStm (print : H P → List (String × XJ P) → XJ P → String) : List String → Stm P → Bds P → M P (Bds P)
  | _, .base s, ρ => evalS C.E C.K J ρ s
  | _, .newMap x l, ρ => M.bind (evalL C J ρ (flat l)) (fun vs => M.bind (allocObj (pack (flat (buildMap C (pairs vs))))) (fun d =>
      M.bind (allocObj (.mapOf d)) (fun v => M.pure ((x, .js v) :: ρ))))
  | _, .newSet x l, ρ => M.bind (evalL C J ρ l) (fun vs => M.bind (allocObj (pack (buildSet C vs))) (fun d => M.bind (allocObj (.setOf d)) (fun v => M.pure ((x, .js v) :: ρ))))
  | ign, .snap x e, ρ => M.bind (evalE C.E C.K J ρ e) (fun v => M.bind (snapshotCall C ign v) (fun c => M.pure ((x, .js c) :: ρ)))
  | _, .dump e known, ρ => M.bind (evalE C.E C.K J ρ e) (fun v => M.bind (evalL C J ρ (known.map (·.2))) (fun vs h =>
      M.bind (printL (print h ((known.map (·.1)).zip vs) v)) (fun _ => M.pure ρ) h))
  | ign, .comment text s, ρ => evalStm print (commentCodes text ++ ign) s ρ
  | _, .skip, ρ => M.pure ρ
  | ign, .seq a b, ρ => M.bind (evalStm print ign a ρ) (evalStm print ign b)
  | ign, .attempt s, ρ => fun h => (evalStm print ign s ρ h).bind (fun r => match r with
      | .ok _ h' => .ret (.ok ρ h')
      | .err x h' => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ) h')

/-- An event handler, or a script. -/
def script (print : H P → List (String × XJ P) → XJ P → String) (s : Stm P) (ρ : Bds P) : M P Unit := M.bind (evalStm C J print [] s ρ) (fun _ => M.pure ())

/-- An effect whose function has the statement `s` as its body (sec-updatereaction). -/
def effectOf (print : H P → List (String × XJ P) → XJ P → String) (s : Stm P) (ρ : Bds P) : Eff (SV P) :=
  react .effect (Pkg04State06.bodyOf .effect (evalStm C J print [] s ρ))

end steps

end SvelteReactivity.Pkg04State11
