/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: the objects that `readonly` (sec-store-readonly), `toStore` (steps 5 to 8 of sec-store-tostore) and
  `fromStore` (sec-fromstoreobject) return, on a model of ECMAScript objects: a heap of objects with a prototype, data and accessor properties, and functions.

  User code is any function `H n` of the `this` value, the arguments and the state (`World`), which contains the heap; it can change every object. `call`, `getV` and `setV` are
  Call, GetV and Set of ECMA-262 for these objects; the number `k` bounds the depth of the calls. The command `store-objects` runs these functions.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-bridges).
-/
import SvelteStdlib.Pkg03Scoping05

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace Objects

open Pkg03Scoping05 (Val Exn)

/-- A function: one of user code; the intrinsic `Function.prototype.bind`; a bound function (ECMA-262, BoundFunctionCreate); updateFn of step 6.b of sec-store-tostore; the setter of
    sec-fromstoreobject step 2. -/
inductive Fn where
  | user (n : Nat)
  | bind
  | bound (target this : Val) (args : List Val)
  | updater (get set : Val)
  | setter (store : Val)
deriving DecidableEq, Repr

/-- A property: a data property, or an accessor property with [[Get]] and [[Set]] (`undef` if there is none). -/
inductive Prop' where
  | data (v : Val)
  | accessor (get set : Val)
deriving DecidableEq, Repr

structure Obj where
  proto : Option Nat
  props : List (String × Prop')
  fn : Option Fn
deriving DecidableEq, Repr

/-- The heap, with the number of the next object, and a state of user code. -/
structure World where
  heap : Nat → Option Obj
  next : Nat
  user : List (Nat × Val × List Val)

/-- A computation: it completes normally or throws, and changes the state. -/
abbrev Run (α : Type) := World → Except Exn α × World

def Run.pure {α : Type} (a : α) : Run α := fun w => (.ok a, w)
def Run.throw {α : Type} (e : Exn) : Run α := fun w => (.error e, w)
/-- `?` of the algorithms: an exception ends the computation. -/
def Run.bind {α β : Type} (x : Run α) (f : α → Run β) : Run β := fun w => match x w with
  | (.ok a, w) => f a w
  | (.error e, w) => (.error e, w)

instance : Monad Run where
  pure := Run.pure
  bind := Run.bind

/-- %Object.prototype%, %Function.prototype% and %Function.prototype.bind% in the heap. -/
def objectProto : Nat := 0
def functionProto : Nat := 1
def bindFn : Nat := 2

def alloc (o : Obj) : Run Val := fun w => (.ok (.obj w.next), { w with heap := fun i => if i = w.next then some o else w.heap i, next := w.next + 1 })

/-- The property `key` of the object `o` or of its prototypes. (`n` bounds the length of the chain.) -/
def find (heap : Nat → Option Obj) (key : String) : Nat → Nat → Option Prop'
  | 0, _ => none
  | n + 1, o => match heap o with
    | none => none
    | some x => match x.props.lookup key with
      | some p => some p
      | none => match x.proto with
        | none => none
        | some q => find heap key n q

/-- HasProperty. The chain of prototypes is not longer than the number of objects. -/
def World.property (w : World) (o : Nat) (key : String) : Option Prop' := find w.heap key w.next o

def World.fnOf (w : World) : Val → Option Fn
  | .obj o => (w.heap o).bind (·.fn)
  | _ => none

/-- ToBoolean. -/
def toBool : Val → Bool
  | .undef | .null | .negz | .nan => false
  | .bool b => b
  | .num n => n ≠ 0
  | .str s => s ≠ ""
  | .obj _ => true

variable (H : Nat → Val → List Val → Run Val)

mutual
/-- Call(f, this, args). -/
def call : Nat → Val → Val → List Val → Run Val
  | 0, _, _, _ => Run.throw (.code "depth")
  | k + 1, f, this, args => fun w => match w.fnOf f with
    | none => (.error .typeError, w)
    | some (.user n) => H n this args w
    | some .bind => if (w.fnOf this).isSome then alloc ⟨some functionProto, [], some (.bound this (args.headD Val.undef) args.tail)⟩ w else (.error .typeError, w)
    | some (.bound t th bs) => call k t th (bs ++ args) w
    | some (.updater get set) => (do
        let v ← call k get .undef []
        let r ← call k (args.headD Val.undef) .undef [v]
        call k set .undef [r]) w
    | some (.setter store) => (do
        let m ← getV k store "set"
        let _ ← call k m store [args.headD Val.undef]
        Run.pure Val.undef) w
/-- GetV(v, key). -/
def getV : Nat → Val → String → Run Val
  | 0, _, _ => Run.throw (.code "depth")
  | k + 1, v, key => fun w => match v with
    | .undef | .null => (.error .typeError, w)
    | .obj o => match w.property o key with
      | none => (.ok .undef, w)
      | some (.data x) => (.ok x, w)
      | some (.accessor .undef _) => (.ok .undef, w)
      | some (.accessor g _) => call k g v [] w
    | _ => (.ok .undef, w)
end

/-- Invoke(v, key, args). -/
def invoke (k : Nat) (v : Val) (key : String) (args : List Val) : Run Val := do
  let f ← getV H k v key
  call H k f v args

/-- `obj.key = v` in strict mode for an object that has the own property `key`. -/
def setV (k : Nat) (o : Nat) (key : String) (v : Val) : Run Val := fun w => match (w.heap o).bind (·.props.lookup key) with
  | some (.accessor _ .undef) => (.error .typeError, w)
  | some (.accessor _ s) => match call H k s (.obj o) [v] w with
    | (.ok _, w) => (.ok v, w)
    | (.error e, w) => (.error e, w)
  | some (.data _) => (.ok v, { w with heap := fun i => if i = o then (w.heap o).map fun x => { x with props := x.props.map fun p => if p.1 = key then (key, .data v) else p } else w.heap i })
  | none => (.error .typeError, w)

/-! ### The algorithms -/

/-- `readonly(store)` (sec-store-readonly). -/
def readonly (k : Nat) (store : Val) : Run Val := do
  let subscribe ← getV H k store "subscribe"
  let bound ← invoke H k subscribe "bind" [store]
  alloc ⟨some objectProto, [("subscribe", .data bound)], none⟩

/-- Steps 5 to 8 of `toStore(get, set)` (sec-store-tostore) with the function `subscribe` of the store. They are the same in the server variant. -/
def toStoreObject (get set subscribe : Val) : Run Val :=
  if toBool set then do
    let update ← alloc ⟨some functionProto, [], some (.updater get set)⟩
    alloc ⟨some objectProto, [("set", .data set), ("update", .data update), ("subscribe", .data subscribe)], none⟩
  else alloc ⟨some objectProto, [("subscribe", .data subscribe)], none⟩

/-- FromStoreObject(store, current) (sec-fromstoreobject). HasProperty throws for a value that is no object. -/
def fromStoreObject (store current : Val) : Run Val := fun w => match store with
  | .obj s =>
    if (w.property s "set").isSome then (do
      let setter ← alloc ⟨some functionProto, [], some (.setter store)⟩
      alloc ⟨some objectProto, [("current", .accessor current setter)], none⟩) w
    else alloc ⟨some objectProto, [("current", .accessor current .undef)], none⟩ w
  | _ => (.error .typeError, w)

/-- The own property keys of an object. -/
def World.keys (w : World) : Val → List String
  | .obj o => ((w.heap o).map (·.props.map (·.1))).getD []
  | _ => []

/-- An own property. -/
def World.own (w : World) (v : Val) (key : String) : Option Prop' := match v with
  | .obj o => (w.heap o).bind (·.props.lookup key)
  | _ => none

/-! ### The requirements -/

variable {H}

theorem bind_ok {α β : Type} {x : Run α} {f : α → Run β} {w w' : World} {b : β} (h : (x >>= f) w = (.ok b, w')) : ∃ a w1, x w = (.ok a, w1) ∧ f a w1 = (.ok b, w') := by
  change Run.bind x f w = _ at h
  unfold Run.bind at h
  split at h
  · next a w1 e => exact ⟨a, w1, e, h⟩
  · cases h

theorem bind_eq {α β : Type} (x : Run α) (f : α → Run β) (w : World) : (x >>= f) w = match x w with | (.ok a, w) => f a w | (.error e, w) => (.error e, w) := rfl

theorem alloc_eq {o : Obj} {w w' : World} {v : Val} (h : alloc o w = (.ok v, w')) : v = .obj w.next ∧ w'.heap w.next = some o ∧ ∀ i, i ≠ w.next → w'.heap i = w.heap i := by
  cases h; exact ⟨rfl, by simp, fun i hi => by simp [hi]⟩

/-- The function that `subscribe` of the result of `readonly` is: a bound function. -/
def Bound (w : World) (v target this : Val) : Prop := w.fnOf v = some (.bound target this [])

/-- lib.store.readonly, the object: for every store and any user code, if `readonly(store)` returns, it returns an object whose only own property is `subscribe`. -/
theorem readonly_keys {k : Nat} {store r : Val} {w w' : World} (h : readonly H k store w = (.ok r, w')) : w'.keys r = ["subscribe"] := by
  obtain ⟨_, w1, _, h⟩ := bind_ok h
  obtain ⟨_, w2, _, h⟩ := bind_ok h
  obtain ⟨rfl, h2, _⟩ := alloc_eq h
  simp [World.keys, h2]

/-- lib.store.readonly, the function: `readonly(store)` reads `store.subscribe` once (`subscribe`, which can be a getter or be inherited). `hb` says that the `bind` that this function has is the intrinsic one. Then `subscribe` of the result is a function which, whatever `this` value and arguments `args` it is called
    with, and in whatever state (as long as the function object itself is what it was), does exactly what the call of `subscribe` with `store` as `this` and the same arguments does, with the same result or exception. -/
theorem readonly_subscribe {k : Nat} {store r subscribe : Val} {w w1 w' : World} (h : readonly H (k + 2) store w = (.ok r, w')) (hs : getV H (k + 2) store "subscribe" w = (.ok subscribe, w1))
    (hb : getV H (k + 2) subscribe "bind" w1 = (.ok (.obj bindFn), w1)) (hi : w1.fnOf (.obj bindFn) = some .bind) :
    ∃ f, w'.own r "subscribe" = some (.data f) ∧ Bound w' f subscribe store ∧
      ∀ (w2 : World), Bound w2 f subscribe store → ∀ (n : Nat) (this : Val) (args : List Val), call H (n + 1) f this args w2 = call H n subscribe store args w2 := by
  obtain ⟨s, w1', e1, h⟩ := bind_ok h
  rw [hs] at e1; cases e1
  obtain ⟨b, w2, e2, h⟩ := bind_ok h
  obtain ⟨g, w3, e3, e2⟩ := bind_ok e2
  rw [hb] at e3; cases e3
  have e4 : call H (k + 2) (.obj bindFn) subscribe [store] w1 = if (w1.fnOf subscribe).isSome then alloc ⟨some functionProto, [], some (.bound subscribe store [])⟩ w1 else (.error .typeError, w1) := by
    rw [call]; simp only [hi, List.headD_cons, List.tail_cons]
  rw [e4] at e2
  split at e2
  · obtain ⟨rfl, a1, _⟩ := alloc_eq e2
    have e2' : w2.next = w1.next + 1 := by cases e2; rfl
    obtain ⟨rfl, a2, a3⟩ := alloc_eq h
    refine ⟨.obj w1.next, by simp [World.own, a2, List.lookup], ?_, fun w2' hw n this args => ?_⟩
    · show (w'.heap w1.next).bind (·.fn) = _
      rw [a3 _ (by rw [e2']; exact Nat.ne_of_lt (Nat.lt_succ_self _)), a1]; rfl
    · unfold Bound at hw
      rw [call]; simp only [hw, List.nil_append]
  · cases e2

/-- lib.store.readonly: `readonly(store)` returns whenever `subscribe` of the store is a function whose `bind` is the intrinsic one, so `readonly_keys` and `readonly_subscribe` are about every such store. -/
theorem readonly_returns {k : Nat} {store subscribe : Val} {w w1 : World} (hs : getV H (k + 2) store "subscribe" w = (.ok subscribe, w1)) (hb : getV H (k + 2) subscribe "bind" w1 = (.ok (.obj bindFn), w1))
    (hi : w1.fnOf (.obj bindFn) = some .bind) (hf : (w1.fnOf subscribe).isSome) : ∃ r w', readonly H (k + 2) store w = (.ok r, w') := by
  unfold readonly invoke
  simp only [bind_eq, hs, hb]
  rw [call]
  simp only [hi, hf, ite_true]
  exact ⟨_, _, rfl⟩

/-- lib.store.tostore.readable and lib.store.tostore.writable: steps 5 to 8 of `toStore` return an object for all arguments, so the two theorems are about every call. -/
theorem tostore_returns (get set subscribe : Val) (w : World) : ∃ r w', toStoreObject get set subscribe w = (.ok r, w') := by
  unfold toStoreObject
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- lib.store.fromstore.setter: `fromStore` returns an object for every store that is an object. -/
theorem fromstore_returns (s : Nat) (current : Val) (w : World) : ∃ r w', fromStoreObject (.obj s) current w = (.ok r, w') := by
  unfold fromStoreObject
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- lib.store.tostore.readable: without a truthy argument `set`, the only own property of the object is `subscribe`, the function of the store. -/
theorem tostore_readable {get set subscribe r : Val} {w w' : World} (ht : toBool set = false) (h : toStoreObject get set subscribe w = (.ok r, w')) :
    w'.keys r = ["subscribe"] ∧ w'.own r "subscribe" = some (.data subscribe) := by
  unfold toStoreObject at h
  rw [ht] at h
  obtain ⟨rfl, h2, _⟩ := alloc_eq h
  simp [World.keys, World.own, h2, List.lookup]

/-- What `update(fn)` of the object does: the value `x` of get, then the result `y` of fn for it, then the call of set with it; an exception ends it. -/
def updates (H : Nat → Val → List Val → Run Val) (k : Nat) (get set fn : Val) (w : World) : Except Exn Val × World :=
  match call H k get .undef [] w with
  | (.error e, w1) => (.error e, w1)
  | (.ok x, w1) => match call H k fn .undef [x] w1 with
    | (.error e, w2) => (.error e, w2)
    | (.ok y, w2) => call H k set .undef [y] w2

/-- lib.store.tostore.writable: with a truthy argument `set` the object has the own properties `set`, `update` and `subscribe`; `set` is the argument itself; and `update` is a function that, with any
    `this` value and in every state in which the function object is what it was, calls `set` with the result of `fn` for the result of `get`, and returns its result (`updates`). -/
theorem tostore_writable {get set subscribe r : Val} {w w' : World} (ht : toBool set = true) (h : toStoreObject get set subscribe w = (.ok r, w')) :
    w'.keys r = ["set", "update", "subscribe"] ∧ w'.own r "set" = some (.data set) ∧ w'.own r "subscribe" = some (.data subscribe) ∧
    ∃ u, w'.own r "update" = some (.data u) ∧ w'.fnOf u = some (.updater get set) ∧
      ∀ (w2 : World), w2.fnOf u = some (.updater get set) → ∀ (k : Nat) (this fn : Val), call H (k + 1) u this [fn] w2 = updates H k get set fn w2 := by
  unfold toStoreObject at h
  rw [ht] at h
  obtain ⟨u, w1, e1, h⟩ := bind_ok h
  obtain ⟨rfl, a1, _⟩ := alloc_eq e1
  have e2 : w1.next = w.next + 1 := by cases e1; rfl
  obtain ⟨rfl, a2, a3⟩ := alloc_eq h
  refine ⟨by simp [World.keys, a2], by simp [World.own, a2, List.lookup], by simp [World.own, a2, List.lookup], .obj w.next, by simp [World.own, a2, List.lookup], ?_, fun w2 hw k this fn => ?_⟩
  · show (w'.heap w.next).bind (·.fn) = _
    rw [a3 _ (by rw [e2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)), a1]; rfl
  · rw [call]
    simp only [hw, List.headD_cons, bind_eq, updates]
    split <;> rename_i e <;> rw [e]
    dsimp only
    split <;> rename_i e <;> rw [e]

/-- The same for functions of user code: `update(fn)` calls get without arguments, fn with its result `x`, and set with the result `y` of fn; fn gets the state that get left, and set that of fn. -/
theorem update_user {w w1 w2 : World} {u get set fn x y : Val} {g f s : Nat} (hu : w.fnOf u = some (.updater get set)) (hg : w.fnOf get = some (.user g)) (h1 : H g .undef [] w = (.ok x, w1))
    (hf : w1.fnOf fn = some (.user f)) (h2 : H f .undef [x] w1 = (.ok y, w2)) (hs : w2.fnOf set = some (.user s)) (k : Nat) (this : Val) :
    call H (k + 2) u this [fn] w = H s .undef [y] w2 := by
  rw [call]
  simp only [hu, List.headD_cons, bind_eq]
  rw [call]; simp only [hg, h1]
  rw [call]; simp only [hf, h2]
  rw [call]; simp only [hs]

/-- lib.store.fromstore.setter, the property: `current` is the only own property, an accessor property with the given getter; it has a setter exactly if `store` has a property `set`, its own or an inherited one, when `fromStore` is called. -/
theorem fromstore_property {s : Nat} {current r : Val} {w w' : World} (h : fromStoreObject (.obj s) current w = (.ok r, w')) : w'.keys r = ["current"] ∧
    ∃ st, w'.own r "current" = some (.accessor current st) ∧ (st = .undef ↔ w.property s "set" = none) := by
  unfold fromStoreObject at h
  dsimp only at h
  split at h
  · next hp =>
    obtain ⟨u, w1, e1, h⟩ := bind_ok h
    obtain ⟨rfl, a1, _⟩ := alloc_eq e1
    obtain ⟨rfl, a2, _⟩ := alloc_eq h
    refine ⟨by simp [World.keys, a2], _, by simp only [World.own, a2]; rfl, by simp, fun hn => by rw [hn] at hp; cases hp⟩
  · next hp =>
    obtain ⟨rfl, a2, _⟩ := alloc_eq h
    refine ⟨by simp [World.keys, a2], _, by simp only [World.own, a2]; rfl, fun _ => by simpa using hp, fun _ => rfl⟩

/-- lib.store.fromstore.setter, assignments. If the store has a property `set`, an assignment of `v` to `current`, in every state in which the object and its setter are what they were, is the call of the method `set` that the store has then, with
    the store as `this` and the argument `v`; its exception is that of the assignment. If the store has none, the assignment throws a TypeError and changes nothing. -/
theorem fromstore_assign {s : Nat} {current r : Val} {w w' : World} (h : fromStoreObject (.obj s) current w = (.ok r, w')) (v : Val) (k : Nat) : ∃ o, r = .obj o ∧
    if (w.property s "set").isSome then ∃ f, w'.own r "current" = some (.accessor current f) ∧ w'.fnOf f = some (.setter (.obj s)) ∧ ∀ w2 : World, w2.heap o = w'.heap o → w2.fnOf f = w'.fnOf f →
        setV H (k + 1) o "current" v w2 = (match invoke H k (.obj s) "set" [v] w2 with | (.ok _, w3) => (.ok v, w3) | (.error e, w3) => (.error e, w3))
    else ∀ w2 : World, w2.heap o = w'.heap o → setV H (k + 1) o "current" v w2 = (.error .typeError, w2) := by
  unfold fromStoreObject at h
  dsimp only at h
  split at h
  · next hp =>
    obtain ⟨u, w1, e1, h⟩ := bind_ok h
    obtain ⟨rfl, a1, _⟩ := alloc_eq e1
    have e2 : w1.next = w.next + 1 := by cases e1; rfl
    obtain ⟨rfl, a2, a3⟩ := alloc_eq h
    refine ⟨_, rfl, ?_⟩
    rw [ite_eq_left hp]
    have hfn : w'.fnOf (.obj w.next) = some (.setter (.obj s)) := by
      show (w'.heap w.next).bind (·.fn) = _
      rw [a3 _ (by rw [e2]; exact Nat.ne_of_lt (Nat.lt_succ_self _)), a1]; rfl
    refine ⟨.obj w.next, by simp only [World.own, a2]; rfl, hfn, fun w2 hw hf => ?_⟩
    rw [hfn] at hf
    unfold setV
    rw [hw, a2]
    simp only [Option.bind_some, List.lookup, beq_self_eq_true]
    rw [call]
    simp only [hf, List.headD_cons, bind_eq, invoke]
    cases getV H k (.obj s) "set" w2 with
    | mk r w3 =>
      cases r with
      | error e => rfl
      | ok m =>
        dsimp only
        cases call H k m (.obj s) [v] w3 with
        | mk r w4 => cases r <;> rfl
  · next hp =>
    obtain ⟨rfl, a2, _⟩ := alloc_eq h
    refine ⟨_, rfl, ?_⟩
    rw [ite_eq_right hp]
    intro w2 hw
    unfold setV
    rw [hw, a2]; rfl

end Objects
end Pkg20StdlibReactivity08
end SvelteStdlib
