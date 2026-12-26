/-
  Annex D.1, package 04-state-08 (sec-state-proxy-internal-methods): get, set, `in`, definition, deletion and enumeration
  of the properties of state proxies, over the machine with state proxies of `StateExt*.lean`.

  The reads are those of `StateExtProxy.lean` (`pget`, `phas`, `pgop`, `pownKeys`) and so is `pdelete`. New here:

  * `setY`: StateProxySet with the Set of `Pkg04State05` (`setSrc`) for every key, and with the reaction that step 7.b names for the
    sources of the state proxy that it stores; `defineY`: StateProxyDefineOwnProperty, built from the same steps.
  * `ecma`: the invariants of ECMA-262 10.5 that a Proxy object checks after a trap, which `Env.inv` leaves open, and
    `defineOk`: the one of [[DefineOwnProperty]], for every descriptor that step 1 accepts.
  * `freezeY`: `Object.freeze` of a state proxy (SetIntegrityLevel, ECMA-262 7.3.15).
  * `Ex`, `Sm`, `evalE`, `evalS`: the programs that the command runs, with the value of an assignment expression.

  Simplification: that `Object.freeze` makes the target non-extensible is seen by the rest of the call only.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-inheritedwriteignored, sec-stateproxyhas,
  sec-stateproxygetownproperty, sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys,
  sec-createpropertysource, sec-istrackedownproperty.
-/
import SvelteReactivity.Pkg04State06Changes

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type} [DecidableEq P]

/-! ### The invariants of Proxy objects -/

/-- Whether a property descriptor is of a configurable property. -/
def conf : Desc P → Bool
  | .data _ _ _ c => c
  | .acc _ _ _ c => c

/-- Whether a list has no key twice. -/
def noDup : List PKey → Bool
  | [] => true
  | k :: ks => !ks.contains k && noDup ks

/-- SameValue (ECMA-262 7.2.9): primitives by the oracle, objects by identity. -/
def sameV (O : POracle P) : XJ P → XJ P → Bool
  | .prim p, .prim q => O.sameValue p q
  | .prim _, _ => false
  | _, .prim _ => false
  | a, b => decide (a = b)

/-- IsCompatiblePropertyDescriptor (ECMA-262 10.1.6.2) of the descriptor `res`, which has all its fields, with the property
  `td` of the target, or none. -/
def compatible (O : POracle P) (ext : Bool) : Option (Desc P) → Desc P → Bool
  | none, _ => ext
  | some (.data x w e false), .data v w' e' c' => !c' && decide (e' = e) && (w || (!w' && sameV O v x))
  | some (.acc g s e false), .acc g' s' e' c' => !c' && decide (e' = e) && decide (g' = g) && decide (s' = s)
  | some (.data _ _ _ false), .acc _ _ _ _ => false
  | some (.acc _ _ _ false), .data _ _ _ _ => false
  | some _, _ => true

/-- The invariants that a Proxy object checks after its traps (ECMA-262 10.5.5, 10.5.6, 10.5.9 to 10.5.11): `false` is a
  `TypeError`. `ext` is [[IsExtensible]] of the target, `td` its own property, `tds` all of them. -/
def ecma (O : POracle P) : PInv P where
  set := fun td v => match td with
    | some (.data x false _ false) => sameV O v x
    | some (.acc _ none _ false) => false
    | _ => true
  del := fun ext td => match td with
    | none => true
    | some d => conf d && ext
  keys := fun ext tds res =>
    noDup res && tds.all (fun kd => (conf kd.2 && ext) || res.contains kd.1) && (ext || res.all (fun k => tds.any (fun kd => decide (kd.1 = k))))
  gop := fun ext td res => match res with
    | none => match td with
      | none => true
      | some d => conf d && ext
    | some d => compatible O ext td d && (conf d || match td with
        | none => false
        | some t => !conf t && (match d, t with | .data _ false _ _, .data _ true _ _ => false | _, _ => true))
  define := fun ext td v => match td with
    | none => ext
    | some (.data x w _ false) => w || sameV O v x
    | some (.acc _ _ _ false) => false
    | _ => true

/-- The invariant of [[DefineOwnProperty]] (ECMA-262 10.5.6) for a descriptor with the value `v` that step 1 of
  sec-stateproxydefineownproperty accepts: no field of it is `false`, and a field that is present must agree with a
  property of the target that is not configurable. -/
def defineOk (O : POracle P) (ext : Bool) (d : DIn P) (v : XJ P) : Option (Desc P) → Bool
  | none => ext
  | some (.data x w e false) => decide (d.c = none) && (d.e.isNone || e) && (w || (decide (d.w = none) && sameV O v x))
  | some (.acc _ _ _ false) => false
  | some _ => true

/-! ### Writes -/

variable (E : Env P)

/-- CreateStateProxy(value) performed as if by the reaction in which `P` was created (step 7.b of sec-stateproxyset). -/
def nested (r : PR P) (v : XJ P) : M P (XJ P) := fun h => proxifyO E (ownAs h r.born) v h

/-- Set(s, w) where `w` is what the conversion `c` of the value gives. -/
def put (s : Nat) (c : M P (XJ P)) : M P Unit := M.bind c (fun pv => setSrc E.O s (.js pv))

/-- Step 6.a of sec-stateproxyset, and steps 5.b and 7 of sec-stateproxydefineownproperty: a new source for the key, and its
  Set. -/
def storeNew (i : Nat) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (createProp i k (.js .undef)) (fun s => put E s (proxify E v))

/-- Step 7 of sec-stateproxyset, and steps 6 and 7 of sec-stateproxydefineownproperty: whether the property was present, and
  the Set of its source. -/
def storeOld (s : Nat) (c : M P (XJ P)) : M P Bool :=
  M.bind (M.peekS s) (fun old => M.bind (put E s c) (fun _ => M.pure (decide (old ≠ .missing))))

/-- Step 10 of sec-stateproxyset for a property that was absent: the length of an array, and [[Version]]. -/
def grow (i : Nat) (k : PKey) : M P Unit :=
  M.bind M.getH (fun h => match prxAt h i with
    | some r => M.bind (extendLen E r k) (fun _ => bumpVersion r)
    | none => M.pure ())

/-- Steps 6 to 11 of StateProxySet (sec-stateproxyset); `has0` is `has` of step 4. -/
def setTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : M P Unit :=
  M.bind (match srcOf r.sources k with
      | none => M.bind M.getH (fun h =>
          if !has0 || tracked E h.objs r.target k then M.bind (storeNew E i k v) (fun _ => M.pure has0) else M.pure has0)
      | some s => storeOld E s (nested E r v))
    (fun has => M.bind M.getH (fun h => M.bind (callSetter E i r k v h.objs) (fun _ => if has then M.pure () else grow E i k)))

/-- Step 4 of sec-stateproxyset. -/
def hasOwn (h : H P) (r : PR P) (k : PKey) : Bool := (tGop E h.objs r.target k).isSome || inhIgnored E h.objs r.target k

/-- Step 5.g and 5.h of sec-stateproxyset for the new length `n`: the indices from `n` to the length are removed. -/
def cut (i : Nat) (r : PR P) (n : Nat) : M P Unit :=
  M.bind (match srcOf r.sources PKey.length with
      | some ls => M.peekS ls
      | none => M.pure .missing) (fun l =>
    M.bind (truncate E i (List.range' n (lenOfSV E l - n))) (fun removed => if removed then bumpVersion r else M.pure ()))

/-- StateProxySet(P, key, value, receiver) (sec-stateproxyset), with the proxy as receiver. -/
def setY (i : Nat) (k : PKey) (v : XJ P) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r => M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
      if r.isArray = true ∧ k = PKey.length then
        M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r k (.prim (E.O.ofNat n)) (hasOwn E h r k)))
      else setTail E i r k v (hasOwn E h r k))) h

/-- The check of an invariant of a Proxy object: a `TypeError` when it fails. -/
def verify (b : Bool) : M P Unit := if b then M.pure () else M.throw .typeError

/-- [[Set]] of a state proxy: the trap, then the invariant of ECMA-262 10.5.9. -/
def proxySetY (i : Nat) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (setY E i k v) (fun _ => M.bind M.getH (fun h => match prxAt h i with
    | some r => verify (E.inv.set (tGop E h.objs r.target k) v)
    | none => M.pure ()))

/-- Whether step 1 of sec-stateproxydefineownproperty rejects the descriptor. -/
def fixed (d : DIn P) : Bool :=
  d.value.isNone || d.accessor || decide (d.c = some false) || decide (d.e = some false) || decide (d.w = some false)

/-- Steps 3 to 9 of StateProxyDefineOwnProperty (sec-stateproxydefineownproperty). -/
def defineTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
    M.bind (match srcOf r.sources k with
        | none => M.bind (storeNew E i k v) (fun _ => M.pure (tGop E h.objs r.target k).isSome)
        | some s => storeOld E s (proxify E v))
      (fun has => if has then M.pure () else grow E i k)))

/-- [[DefineOwnProperty]] of a state proxy: StateProxyDefineOwnProperty(P, key, desc) (sec-stateproxydefineownproperty), then
  the invariant of ECMA-262 10.5.6. -/
def defineY (i : Nat) (k : PKey) (d : DIn P) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r =>
    if fixed d then M.throw (.rt "state_descriptors_fixed") h
    else M.bind (if r.isArray = true ∧ k = PKey.length then setY E i k (d.value.getD .undef) else defineTail E i r k (d.value.getD .undef))
      (fun _ => M.bind M.getH (fun h => verify (defineOk E.O (tExt E r.target) d (d.value.getD .undef) (tGop E h.objs r.target k)))) h

/-! ### `Object.freeze` -/

/-- StateProxyOwnKeys(P) (sec-stateproxyownkeys) and its invariant (ECMA-262 10.5.11); with `fz`, the target is not
  extensible, whatever it was before. -/
def keysX (fz : Bool) (i : Nat) : M P (List PKey) := fun h =>
  match prxAt h i with
  | none => M.pure [] h
  | some r => M.bind (M.getS r.version) (fun _ => M.bind (presentKeys r h (tKeys E h.objs r.target)) (fun tk =>
      M.bind (addedKeys E h r.target r.sources) (fun ak =>
        if E.inv.keys (!fz && tExt E r.target) (tDescs E h.objs r.target) (tk ++ ak) then M.pure (tk ++ ak) else M.throw .typeError))) h

/-- Steps 3 to 5 of sec-stateproxygetownproperty: the descriptor, for the property `d` of the target. -/
def descOf (r : PR P) (k : PKey) (d : Option (Desc P)) : M P (Option (Desc P)) :=
  match srcOf r.sources k with
  | some s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then none else match d with
      | some (.data _ w e c) => some (.data (decode v) w e c)
      | _ => some (.data (decode v) true true true)))
  | none => M.pure d

/-- StateProxyGetOwnProperty(P, key) (sec-stateproxygetownproperty) and its invariant (ECMA-262 10.5.5); `fz` as in
  `keysX`. -/
def gopX (fz : Bool) (i : Nat) (k : PKey) : M P (Option (Desc P)) :=
  M.bind (phas E i k) (fun _ => M.bind M.getH (fun h => match prxAt h i with
    | none => M.pure none
    | some r => M.bind (descOf r k (tGop E h.objs r.target k)) (fun res =>
        if E.inv.gop (!fz && tExt E r.target) (tGop E h.objs r.target k) res then M.pure res else M.throw .typeError)))

/-- The descriptor with which SetIntegrityLevel defines a property again (step 7.b of ECMA-262 7.3.15): `configurable` is
  `false`, and `writable` for a data property; it has no value. -/
def freezeDesc : Desc P → DIn P
  | .data _ _ _ _ => { value := none, w := some false, c := some false }
  | .acc _ _ _ _ => { value := none, c := some false }

/-- Step 7 of SetIntegrityLevel for the keys of a list. -/
def freezeKeys (i : Nat) : List PKey → M P Unit
  | [] => M.pure ()
  | k :: ks => M.bind (gopX E true i k) (fun d => match d with
      | none => freezeKeys i ks
      | some d => M.bind (defineY E i k (freezeDesc d)) (fun _ => freezeKeys i ks))

/-- `Object.freeze(p)` of a state proxy (SetIntegrityLevel, ECMA-262 7.3.15): [[PreventExtensions]] is forwarded to the target,
  then the keys are enumerated, and each property is read and defined again. -/
def freezeY (i : Nat) : M P Unit := M.bind (keysX E true i) (freezeKeys E i)

/-! ### Programs -/

/-- [[Set]] of a value: state proxies, and the ordinary objects of the program. -/
def setValY (o : XJ P) (k : PKey) (v : XJ P) : M P Unit :=
  match proxyOf E o with
  | some i => proxySetY E i k v
  | none => match o with
    | .ho i => objSet E i k v
    | _ => M.pure ()

/-- What a program needs of ECMAScript: the Booleans, and what is printed for a value, a list of keys, a descriptor and an
  exception. -/
structure Js (P : Type) where
  bool : Bool → P
  value : XJ P → String
  keys : List PKey → String
  desc : Option (Desc P) → String
  thrown : Err → String

/-- Expressions: literals, an object outside the runtime, a variable, `o[k]`, `k in o`, `a === b`, `o[k] = e`, `delete o[k]`,
  and `untrack(() => e)`. `fld o k e` is the literal `o` with one more property. -/
inductive Ex (P : Type) where
  | prim (p : P)
  | undef
  | host (a : Nat)
  | obj (arr : Bool)
  | fld (o : Ex P) (k : PKey) (e : Ex P)
  | var (x : Nat)
  | get (o : Ex P) (k : PKey)
  | has (o : Ex P) (k : PKey)
  | same (a b : Ex P)
  | asg (o : Ex P) (k : PKey) (e : Ex P)
  | del (o : Ex P) (k : PKey)
  | untrack (e : Ex P)

/-- Statements: an expression, `const x = $state(e)` and `const x = e`, `print(e)`, `print(Reflect.ownKeys(o))` or
  `print(Object.keys(o))`, `print(Object.getOwnPropertyDescriptor(o, k))`, `Object.defineProperty(o, k, d)`,
  `Object.freeze(o)`, and a statement in `try` that prints the exception. -/
inductive Sm (P : Type) where
  | run (e : Ex P)
  | state (x : Nat) (e : Ex P)
  | const (x : Nat) (e : Ex P)
  | print (e : Ex P)
  | keys (own : Bool) (o : Ex P)
  | desc (o : Ex P) (k : PKey)
  | define (o : Ex P) (k : PKey) (v : Option (Ex P)) (w e c : Option Bool) (accessor : Bool)
  | freeze (o : Ex P)
  | attempt (s : Sm P)

/-- The values of the constants of a scope: the state variables of these programs are not assigned. -/
abbrev Env' (P : Type) : Type := List (Nat × XJ P)

/-- The value of a constant. -/
def look (ρ : Env' P) (x : Nat) : XJ P := match ρ.find? (fun p => p.1 == x) with | some p => p.2 | none => .undef

/-- A line of the log (instrumentation). -/
def printL (s : String) : M P Unit := fun h => .ret (.ok () { h with log := h.log ++ [s] })

variable (J : Js P)

/-- The evaluation of an expression. The value of an assignment is that of its right operand (ECMA-262 13.15.2 step 1.f),
  and that of `delete` is `true` when it does not throw. -/
def evalE (ρ : Env' P) : Ex P → M P (XJ P)
  | .prim p => M.pure (.prim p)
  | .undef => M.pure .undef
  | .host a => M.pure (.ext a)
  | .obj arr => allocObj (.ord arr [] 0)
  | .fld o k e => M.bind (evalE ρ o) (fun w => M.bind (evalE ρ e) (fun v => match w with
      | .ho i => M.bind (objSet E i k v) (fun _ => M.pure w)
      | _ => M.pure w))
  | .var x => M.pure (look ρ x)
  | .get o k => M.bind (evalE ρ o) (fun w => vGet E w k)
  | .has o k => M.bind (evalE ρ o) (fun w => M.bind (vHas E w k) (fun b => M.pure (.prim (J.bool b))))
  | .same a b => M.bind (evalE ρ a) (fun v => M.bind (evalE ρ b) (fun w => M.pure (.prim (J.bool (xjEq E.O v w)))))
  | .asg o k e => M.bind (evalE ρ o) (fun w => M.bind (evalE ρ e) (fun v => M.bind (setValY E w k v) (fun _ => M.pure v)))
  | .del o k => M.bind (evalE ρ o) (fun w => M.bind (delVal E w k) (fun _ => M.pure (.prim (J.bool true))))
  | .untrack e => StateExt.untrack (evalE ρ e)

/-- The evaluation of the optional value of a descriptor. -/
def evalO (ρ : Env' P) : Option (Ex P) → M P (Option (XJ P))
  | none => M.pure none
  | some e => M.bind (evalE E J ρ e) (fun v => M.pure (some v))

/-- An operation on the state proxy that a value is. -/
def onProxy (w : XJ P) (f : Nat → M P Unit) : M P Unit := match proxyOf E w with | some i => f i | none => M.throw .typeError

/-- The evaluation of a statement: the constants after it. -/
def evalS (ρ : Env' P) : Sm P → M P (Env' P)
  | .run e => M.bind (evalE E J ρ e) (fun _ => M.pure ρ)
  | .const x e => M.bind (evalE E J ρ e) (fun v => M.pure ((x, v) :: ρ))
  | .state x e => M.bind (evalE E J ρ e) (fun v => M.bind (proxify E v) (fun pv => M.pure ((x, pv) :: ρ)))
  | .print e => M.bind (evalE E J ρ e) (fun v => M.bind (printL (J.value v)) (fun _ => M.pure ρ))
  | .keys own o => M.bind (evalE E J ρ o) (fun w => M.bind (if own then vOwnKeys E w else vKeys E w) (fun ks =>
      M.bind (printL (J.keys ks)) (fun _ => M.pure ρ)))
  | .desc o k => M.bind (evalE E J ρ o) (fun w => M.bind (vGop E w k) (fun d => M.bind (printL (J.desc d)) (fun _ => M.pure ρ)))
  | .define o k v w e c a => M.bind (evalE E J ρ o) (fun x => M.bind (evalO E J ρ v) (fun y =>
      M.bind (onProxy E x (fun i => defineY E i k ⟨y, w, e, c, a⟩)) (fun _ => M.pure ρ)))
  | .freeze o => M.bind (evalE E J ρ o) (fun w => M.bind (onProxy E w (freezeY E)) (fun _ => M.pure ρ))
  | .attempt s => fun h => (evalS ρ s h).bind (fun r => match r with
      | .ok _ h' => .ret (.ok ρ h')
      | .err x h' => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ) h')

/-- The evaluation of statements in order: the constants that they leave. -/
def evalP : List (Sm P) → Env' P → M P (Env' P)
  | [], ρ => M.pure ρ
  | s :: ss, ρ => M.bind (evalS E J ρ s) (evalP ss)

/-- An event handler, or the body of a reaction: statements with the constants of the script. -/
def body (ss : List (Sm P)) (ρ : Env' P) : M P Unit := M.bind (evalP E J ss ρ) (fun _ => M.pure ())

end SvelteReactivity.Pkg04State08
