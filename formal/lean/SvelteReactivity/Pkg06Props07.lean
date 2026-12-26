/-
  Annex D.1, package 06-props-07 (sec-props-rest, sec-createrestprops, sec-props-rune-client): the object that the rest property of the pattern of
  `$props()` binds, and the one that the identifier form binds, over the props objects of package 15-components-04.

  * `Target`: the target of a props declaration; `excludedPropNames`: ExcludedPropNames(declarator), with PropNameOf for every form of key (package
    06-props-03); `hidden`: the hidden keys;
  * `RestObj`, `createRest`: CreateRestProps(P, excluded), a Proxy exotic object given by its five traps. The traps `get`, `has`, `ownKeys` and `set` are
    those of `StateIntRunes.lean`; `restGop` is `getOwnPropertyDescriptor`;
  * `objectKeys`, `copyRest`: the operations of ECMAScript that use several traps: `Object.keys(rest)` and `{...rest}`;
  * `putValue`, `Upd`, `write`: an assignment or an update expression whose target is a property of the object, in strict mode code;
  * `Val`, `declareVar`, `readVar`, `assignVar`: the binding itself, an ordinary variable: a slot of the memory that is not a source;
    `getOf`, `hasOf`, `keysOf`, `writeOf`: the operations of the component on the value that the variable holds.

  Simplifications. The own keys of a props object are its String keys; the traps `get`, `has` and `getOwnPropertyDescriptor` take every key. The
  invariants of Proxy objects are not checked: the target of the Proxy is a new extensible object without properties, so the traps satisfy them.
  An own key of an object that the program assigns to the variable is a key of `Object.keys`. The primitive wrapper objects are not modelled.

  Clause references: sec-props-rest, sec-createrestprops, sec-excludedpropnames, sec-propnameof, sec-props-rune-client, sec-props-conventions,
  sec-component-props-layers.
-/
import SvelteReactivity.Pkg15Components04Quiet
import SvelteReactivity.Pkg15Components04Element
import SvelteReactivity.Pkg06Props06Effects
import SvelteStatic.Pkg06Props03

namespace SvelteReactivity.Pkg06Props07

open SvelteReactivity SvelteReactivity.StateExt
open SvelteReactivity.Pkg15Components04 (keyOf)
open SvelteStatic.Pkg06Props03 (PropKey propNameOf)

variable {P : Type} [DecidableEq P]

/-! ### The declaration -/

/-- The target of a props declaration that binds an object (sec-props-rune-syntax): a BindingIdentifier (the identifier form), or an ObjectBindingPattern
  with a rest property, given by the keys of its other properties, in order. -/
inductive Target where
  | identifier
  | pattern (keys : List PropKey)

/-- ExcludedPropNames(declarator) (sec-excludedpropnames). -/
def excludedPropNames : Target → List String
  | .identifier => []
  | .pattern ks => ks.map propNameOf

/-- The hidden keys (step 1 of sec-createrestprops): the excluded names, and the reserved ones (`reserved`, which the implementation defines,
  sec-props-conventions). -/
def hidden (reserved : List String) (t : Target) : List PKey := (excludedPropNames t ++ reserved).map keyOf

/-! ### CreateRestProps -/

/-- The trap `getOwnPropertyDescriptor` (step 2.c of sec-createrestprops). The descriptor has no [[Writable]] field, which is then false. -/
def restGop (Q : PropsObj P) (hid : List PKey) (k : PKey) : M P (Option (Desc P)) :=
  if k ∈ hid then M.pure none
  else M.bind (Q.has k) (fun b => if b then M.bind (Q.get k) (fun v => M.pure (some (.data v false true true))) else M.pure none)

/-- The Proxy exotic object that CreateRestProps returns, given by its traps (sec-createrestprops). -/
structure RestObj (P : Type) where
  get : PKey → M P (XJ P)
  has : PKey → M P Bool
  gop : PKey → M P (Option (Desc P))
  keys : M P (List PKey)
  set : PKey → XJ P → M P Bool

/-- CreateRestProps(P, excluded) (sec-createrestprops), in development mode (`dev`) or in production mode. -/
def createRest (Q : PropsObj P) (hid : List PKey) (dev : Bool) : RestObj P where
  get := restGet Q hid
  has := restHas Q hid
  gop := restGop Q hid
  keys := restKeys Q hid
  set _ _ := restSet dev

/-- The object that a props declaration binds (sec-props-rune-client), over the props object `Q`. -/
def restOf (Q : PropsObj P) (reserved : List String) (t : Target) (dev : Bool) : RestObj P := createRest Q (hidden reserved t) dev

/-! ### The operations of ECMAScript -/

/-- Whether a descriptor is one of an enumerable property. -/
def Enumerable : Desc P → Bool
  | .data _ _ e _ => e
  | .acc _ _ e _ => e

/-- The enumerable ones of the keys `ks`: [[GetOwnProperty]] of each, in order (EnumerableOwnProperties, ECMA-262 7.3.23). -/
def enumKeys (R : RestObj P) : List PKey → M P (List PKey)
  | [] => M.pure []
  | k :: ks => M.bind (R.gop k) (fun d => M.bind (enumKeys R ks) (fun r => M.pure (if d.any Enumerable then k :: r else r)))

/-- `Object.keys(rest)`. -/
def objectKeys (R : RestObj P) : M P (List PKey) := M.bind R.keys (enumKeys R)

/-- The copies of the enumerable ones of the keys `ks` (CopyDataProperties, ECMA-262 7.3.26): [[GetOwnProperty]] and then [[Get]] of each, in order. -/
def copyKeys (R : RestObj P) : List PKey → M P (List (PKey × XJ P))
  | [] => M.pure []
  | k :: ks => M.bind (R.gop k) (fun d =>
      if d.any Enumerable then M.bind (R.get k) (fun v => M.bind (copyKeys R ks) (fun r => M.pure ((k, v) :: r))) else copyKeys R ks)

/-- The properties of `{...rest}`. -/
def copyRest (R : RestObj P) : M P (List (PKey × XJ P)) := M.bind R.keys (copyKeys R)

/-- PutValue on the property `k` of the object, in strict mode code (ECMA-262 6.2.5.6): when [[Set]] returns false, a TypeError is thrown (props.rest.readonly). -/
def putValue (R : RestObj P) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (R.set k v) (fun ok => if ok then M.pure () else M.throw .typeError)

/-- What is written to a property: the value of the right side of `=`, or, for `++`, `--` and compound assignments, a function of the old value. -/
inductive Upd (P : Type) where
  | assign (v : XJ P)
  | update (f : XJ P → M P (XJ P))

/-- An assignment or an update expression whose target is the property `k` of the object (ECMA-262 13.15.2, 13.4). -/
def write (R : RestObj P) (k : PKey) : Upd P → M P Unit
  | .assign v => putValue R k v
  | .update f => M.bind (R.get k) (fun old => M.bind (f old) (putValue R k))

/-! ### The binding -/

/-- The value that the rest binding or the identifier-form binding holds: the object that the declaration created, or another value that the program
  assigned (props.rest.reassign). -/
inductive Val (P : Type) where
  | rest
  | js (v : XJ P)

/-- The property of the slot of a variable that holds the assigned value. -/
def slotKey : PKey := .str "value"

/-- The declaration of the variable (sec-props-rune-client): a new slot of the memory (an environment record of ECMAScript, not a source), which holds the
  object that the declaration created. -/
def declareVar : M P Nat := fun h => .ret (.ok h.objs.length { h with objs := h.objs ++ [.ord false [] 0] })

/-- The value that a slot holds. -/
def slotVal : Option (HObj P) → Val P
  | some (.ord _ ps _) => match propOf ps slotKey with
    | some v => .js v
    | none => .rest
  | _ => .rest

/-- A read of the variable `b` (ECMA-262 GetValue on an environment record): nothing is a signal. -/
def readVar (b : Nat) : M P (Val P) := fun h => .ret (.ok (slotVal h.objs[b]?) h)

/-- The contents of a slot that holds `v`. -/
def slotOf : Val P → HObj P
  | .rest => .ord false [] 0
  | .js v => .ord false [(slotKey, v)] 0

/-- An assignment to the variable `b` (props.rest.reassign). -/
def assignVar (b : Nat) (v : Val P) : M P Unit := fun h => .ret (.ok () { h with objs := lset h.objs b (slotOf v) })

variable (E : Env P) (R : RestObj P)

/-- `x[k]` for a value `x` that the variable held. -/
def getOf (k : PKey) : Val P → M P (XJ P)
  | .rest => R.get k
  | .js v => Pkg06Props06.getMember E v k

/-- `k in x`; a value that is not an object throws a TypeError. -/
def hasOf (k : PKey) : Val P → M P Bool
  | .rest => R.has k
  | .js .undef => M.throw .typeError
  | .js (.prim _) => M.throw .typeError
  | .js v => vHas E v k

/-- `Object.keys(x)`. -/
def keysOf : Val P → M P (List PKey)
  | .rest => objectKeys R
  | .js .undef => M.throw .typeError
  | .js v => vKeys E v

/-- An assignment or an update expression whose target is `x[k]`. -/
def writeOf (k : PKey) (u : Upd P) : Val P → M P Unit
  | .rest => write R k u
  | .js o => match u with
    | .assign v => Pkg06Props06.putMember E o k v
    | .update f => M.bind (Pkg06Props06.getMember E o k) (fun old => M.bind (f old) (Pkg06Props06.putMember E o k))

end SvelteReactivity.Pkg06Props07
