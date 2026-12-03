/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): `$state.snapshot` with every case of
  Clone: `Map` and `Set` (copied shallowly), arrays with holes, plain objects (through their
  internal methods, so a proxy's properties are read), `Date`, `toJSON`, `EventTarget`, and the
  structured clone of other values, with the values that it cannot clone.

  Clause references: sec-snapshot, sec-snapshot-clone, sec-state-snapshot-runtime.
-/
import SvelteReactivity.StateExtProxy

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

variable {P : Type} [DecidableEq P] (E : Env P)

/-- A new ordinary object of the runtime (an object or array literal, a copy) (sec-snapshot-clone). -/
def allocObj (o : HObj P) : M P (XJ P) := fun h =>
  .ret (.ok (.ho h.objs.length) { h with objs := h.objs ++ [o] })

/-- The object `o` with the properties `props`, if it is an ordinary object or array (it keeps its
  kind and length) (sec-snapshot-clone). -/
def HObj.fill (props : List (PKey × XJ P)) : HObj P → HObj P
  | .ord arr _ len => .ord arr props len
  | o => o

/-- Gives the properties of the copy `i` (steps 1.d.iii and 1.e.iii of sec-snapshot-clone: the copy
  is created first, so that a cycle reaches it, and filled afterwards). -/
def fillObj (i : Nat) (props : List (PKey × XJ P)) : M P Unit := fun h =>
  .ret (.ok () { h with objs := match h.objs[i]? with
    | some o => lset h.objs i (o.fill props)
    | none => h.objs })

/-- Emits a runtime warning (Annex C) (sec-snapshot). -/
def warn (code : String) : M P Unit := fun h =>
  .ret (.ok () { h with warns := h.warns ++ [code] })

/-- The entry of `cloned` for a value (step 1.a of sec-snapshot-clone). -/
def clLookup : List (XJ P × XJ P) → XJ P → Option (XJ P)
  | [], _ => none
  | (a, b) :: l, v => if a = v then some b else clLookup l v

/-- What Clone threads through: the `cloned` map and the number of values that could not be
  cloned (`uncloned`, of which only the emptiness matters, step 3 of sec-snapshot). -/
abbrev CSt (P : Type) := List (XJ P × XJ P) × Nat

/-- The number of a copy (sec-snapshot-clone). -/
def hoIdx : XJ P → Nat
  | .ho i => i
  | _ => 0

/-- Step 1.d.iii of Clone for the indices of a list: an index that the value has is copied
  (holes are preserved, state.snapshot.array-holes). `rc` is Clone at the next depth. -/
def cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (v : XJ P) :
    List Nat → List (PKey × XJ P) → CSt P → M P (List (PKey × XJ P) × CSt P)
  | [], acc, st => pure (acc, st)
  | n :: ns, acc, st => do
    let b ← vHas E v (.idx n)
    if b then do
      let x ← vGet E v (.idx n)
      let (y, st) ← rc x st
      cloneIdx rc v ns (acc ++ [(.idx n, y)]) st
    else cloneIdx rc v ns acc st

/-- Step 1.e.iii of Clone for the keys of a list (sec-snapshot-clone). -/
def cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (v : XJ P) :
    List PKey → List (PKey × XJ P) → CSt P → M P (List (PKey × XJ P) × CSt P)
  | [], acc, st => pure (acc, st)
  | k :: ks, acc, st => do
    let x ← vGet E v k
    let (y, st) ← rc x st
    cloneKeys rc v ks (acc ++ [(k, y)]) st

/-- The address of the Date of a value (step 1.f) (sec-snapshot-clone). -/
def dateAddr (h : H P) : XJ P → Nat
  | .ext a => a
  | .ho i => match h.objs[i]? with | some (.dateOf a) => a | _ => 0
  | _ => 0

/-- Whether a value is an EventTarget (step 2) (sec-snapshot-clone). -/
def isEventTarget (h : H P) (v : XJ P) : Bool := kindOf E h.objs v = some .eventTarget

/-- Clone(value, cloned, path, uncloned, original) (sec-snapshot-clone). `fuel` bounds the depth
  (each level of `toJSON` and each nesting of objects uses one); at depth `fuel` the value is
  `undefined`. `orig` is `original` (`undefined` for null). -/
def clone : Nat → XJ P → XJ P → CSt P → M P (XJ P × CSt P)
  | 0, _, _, st => pure (.undef, st)
  | fuel + 1, v, orig, (cl, unc) => fun h =>
    match v with
    | .undef => M.pure (v, (cl, unc)) h
    | .prim p => M.pure (v, (cl, if E.O.isSymbol p then unc + 1 else unc)) h
    | _ =>
      match clLookup cl v with
      | some c => M.pure (c, (cl, unc)) h
      | none =>
        let rc : XJ P → CSt P → M P (XJ P × CSt P) := fun x st => clone fuel x .undef st
        let add : XJ P → List (XJ P × XJ P) := fun c => (v, c) :: (if orig = .undef then cl else (orig, c) :: cl)
        match vKind E h v with
        | some .map => M.bind (allocObj (.mapOf v)) (fun c => M.pure (c, (cl, unc))) h
        | some .set => M.bind (allocObj (.setOf v)) (fun c => M.pure (c, (cl, unc))) h
        | k =>
          if vIsArray E h v then
            (do
              let l ← vGet E v PKey.length
              let n := match l with | .prim q => E.O.toU32 q | _ => 0
              let c ← allocObj (.ord true [] n)
              let (props, st) ← cloneIdx E rc v (List.range n) [] (add c, unc)
              fillObj (hoIdx c) props
              pure (c, st)) h
          else if k = some .plain then
            (do
              let c ← allocObj (.ord false [] 0)
              let ks ← vKeys E v
              let (props, st) ← cloneKeys E rc v ks [] (add c, unc)
              fillObj (hoIdx c) props
              pure (c, st)) h
          else if k = some .date then
            M.bind (allocObj (.dateOf (dateAddr h v))) (fun c => M.pure (c, (cl, unc))) h
          else
            match v with
            | .ext a =>
              match E.T.toJSON a with
              | some f => M.bind (E.fns f v []) (fun x => clone fuel x v (cl, unc)) h
              | none =>
                if isEventTarget E h v then M.pure (v, (cl, unc)) h
                else if E.T.clone a then M.pure (.ext (E.T.cloneOf a), (cl, unc)) h
                else M.pure (v, (cl, unc + 1)) h
            | _ => M.pure (v, (cl, unc + 1)) h

/-- Snapshot(value, warn) (sec-snapshot): the copy, and the warning `state_snapshot_uncloneable`
  once if `warn` and a value could not be cloned (state.snapshot.warning). -/
def snapshot (fuel : Nat) (w : Bool) (v : XJ P) : M P (XJ P) := do
  let (c, (_, unc)) ← clone E fuel v .undef ([], 0)
  if w ∧ unc ≠ 0 then warn "state_snapshot_uncloneable" else pure ()
  pure c

end SvelteReactivity.StateExt
