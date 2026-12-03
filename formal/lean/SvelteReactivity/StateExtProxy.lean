/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): CreateStateProxy and the internal
  methods of state proxies, step by step, over targets with accessors, non-writable,
  non-configurable and inherited keys, symbols, non-extensible (frozen) targets, `defineProperty`,
  and ToPrimitive of an object assigned to `length`; CheckMutation with owned sources; IsStateProxy
  and Unwrap; `$state` and the assignment of a state variable.

  Clause references: sec-isstateproxy, sec-createstateproxy, sec-createpropertysource,
  sec-istrackedownproperty, sec-stateproxyget, sec-stateproxyset, sec-inheritedwriteignored,
  sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxydefineownproperty,
  sec-stateproxydelete, sec-stateproxyownkeys, sec-stateproxysetprototypeof, sec-checkmutation,
  sec-reactivity-owned-sources, sec-unwrap, sec-state-variables.
-/
import SvelteReactivity.StateExtCore

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

variable {P : Type} [DecidableEq P] (E : Env P)

/-! ### Lists of the memory -/

/-- The source of `k` in [[Sources]] (sec-state-proxy-records). -/
def srcOf : List (PKey × Nat) → PKey → Option Nat
  | [], _ => none
  | (k', s) :: l, k => if k' = k then some s else srcOf l k

/-- The first value of `k` in a list of properties (sec-state-proxy-records). -/
def propOf : List (PKey × XJ P) → PKey → Option (XJ P)
  | [], _ => none
  | (k', v) :: l, k => if k' = k then some v else propOf l k

/-- Replaces the `i`-th element of a list (sec-state-proxy-records). -/
def lset {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: l, 0, a => a :: l
  | b :: l, n + 1, a => b :: lset l n a

/-- The state proxy numbered `i` (sec-state-proxy-records). -/
def prxAt (h : H P) (i : Nat) : Option (PR P) := h.prx[i]?

/-! ### The target of a proxy (the ordinary internal methods, ECMA-262 10.1, as the oracle answers
  them for objects outside the runtime, and for the ordinary objects of the runtime) -/

/-- [[GetOwnProperty]] of a target (OrdinaryGetOwnProperty). The ordinary objects of the runtime
  have writable, enumerable, configurable data properties, and an array has its `length`, writable
  and neither enumerable nor configurable (sec-istrackedownproperty). -/
def tGop (os : List (HObj P)) : XJ P → PKey → Option (Desc P)
  | .ext a, k => E.T.gop a k
  | .ho i, k =>
    match os[i]? with
    | some (.ord arr props len) =>
      if arr = true ∧ k = PKey.length then some (.data (.prim (E.O.ofNat len)) true false false)
      else (propOf props k).map (fun v => .data v true true true)
    | _ => none
  | _, _ => none

/-- The prototype of an ordinary object of the runtime (%Object.prototype% or %Array.prototype%) (sec-createstateproxy). -/
def hoProto (os : List (HObj P)) (i : Nat) : Nat :=
  match os[i]? with
  | some (.ord true _ _) => E.T.arrProto
  | _ => E.T.objProto

/-- HasProperty of a target (ECMA-262 7.3.12), along the prototype chain (sec-stateproxyhas). -/
def tHas (os : List (HObj P)) : XJ P → PKey → Bool
  | .ext a, k => E.T.has a k
  | .ho i, k => (tGop E os (.ho i) k).isSome || E.T.has (hoProto E os i) k
  | _, _ => false

/-- The descriptor of `k` on the first object of the prototype chain that has it as an own
  property, when the target does not (step 4 of sec-inheritedwriteignored). -/
def tInh (os : List (HObj P)) : XJ P → PKey → Option (Desc P)
  | .ext a, k => E.T.inh a k
  | .ho i, k =>
    if (tGop E os (.ho i) k).isSome then none
    else match E.T.gop (hoProto E os i) k with
      | some d => some d
      | none => E.T.inh (hoProto E os i) k
  | _, _ => none

/-- [[IsExtensible]] of a target (sec-inheritedwriteignored). -/
def tExt : XJ P → Bool
  | .ext a => E.T.ext a
  | _ => true

/-- [[OwnPropertyKeys]] of a target: the integer indices, then `length` for an array, then the
  other keys (ECMA-262 10.1.11) (sec-stateproxyownkeys). -/
def tKeys (os : List (HObj P)) : XJ P → List PKey
  | .ext a => E.T.keys a
  | .ho i =>
    match os[i]? with
    | some (.ord arr props _) =>
      (props.filter (fun p => match p.1 with | .idx _ => true | _ => false)).map (·.1) ++
        (if arr then [PKey.length] else []) ++
        (props.filter (fun p => match p.1 with | .idx _ => false | _ => true)).map (·.1)
    | _ => []
  | _ => []

/-- The own keys of a target with their descriptors (for the invariants of [[OwnPropertyKeys]]) (sec-stateproxyownkeys). -/
def tDescs (os : List (HObj P)) (t : XJ P) : List (PKey × Desc P) :=
  (tKeys E os t).filterMap (fun k => (tGop E os t k).map (fun d => (k, d)))

/-- The value of the `length` of an array target (step 7 of sec-createstateproxy). -/
def tLen (os : List (HObj P)) (t : XJ P) : Nat :=
  match tGop E os t PKey.length with
  | some (.data (.prim p) _ _ _) => E.O.toU32 p
  | _ => 0

/-- The kind of a target or of another object (`OKind`); a proxy and a value that is not an object
  have none (sec-createstateproxy). -/
def kindOf (os : List (HObj P)) : XJ P → Option OKind
  | .ext a => some (E.T.kind a)
  | .ho i =>
    match os[i]? with
    | some (.ord false _ _) => some .plain
    | some (.ord true _ _) => some .array
    | some (.mapOf _) => some .map
    | some (.setOf _) => some .set
    | some (.dateOf _) => some .date
    | none => some .other
  | _ => none

/-- IsTrackedOwnProperty(P, key) (sec-istrackedownproperty): an own writable data property of the
  target. -/
def tracked (os : List (HObj P)) (t : XJ P) (k : PKey) : Bool :=
  match tGop E os t k with
  | some (.data _ true _ _) => true
  | _ => false

/-- InheritedWriteIgnored(P, key) (sec-inheritedwriteignored). -/
def inhIgnored (os : List (HObj P)) (t : XJ P) (k : PKey) : Bool :=
  if !(tHas E os t k) || (tGop E os t k).isSome then false
  else if !(tExt E t) then true
  else match tInh E os t k with
    | some (.acc _ _ _ _) => true
    | some (.data _ w _ _) => !w
    | none => false

/-- Get(target, key) with a receiver (ECMA-262 10.1.8.1, OrdinaryGet): the value of a data
  property, own or inherited, or the result of calling the getter with the receiver as `this`
  (state.proxy.get-accessor). -/
def tGet (t : XJ P) (k : PKey) (recv : XJ P) : M P (XJ P) := fun h =>
  let call : Option (Desc P) → M P (XJ P) := fun d => match d with
    | some (.data v _ _ _) => M.pure v
    | some (.acc (some g) _ _ _) => E.fns g recv []
    | _ => M.pure .undef
  match tGop E h.objs t k with
  | some d => call (some d) h
  | none => call (tInh E h.objs t k) h

/-! ### IsStateProxy, Unwrap and CreateStateProxy -/

/-- IsStateProxy(value) (sec-isstateproxy): a state proxy, or a user Proxy whose [[Has]] reaches a
  state proxy. -/
def isStateProxy : XJ P → Bool
  | .prx _ => true
  | .ext a => match E.T.kind a with | .wrapper _ => true | _ => false
  | _ => false

/-- The state proxy that a value is or that its [[HasProperty]] reaches (step 1.a of sec-unwrap). -/
def proxyOf : XJ P → Option Nat
  | .prx i => some i
  | .ext a => match E.T.kind a with | .wrapper i => some i | _ => none
  | _ => none

/-- Unwrap(v) (sec-unwrap): the target of the state proxy, or `v`. -/
def unwrap (h : H P) (v : XJ P) : XJ P :=
  match proxyOf E v with
  | some i => match prxAt h i with | some r => r.target | none => v
  | none => v

/-- Whether ActiveReaction is not null (step 3 of sec-createsource: the sources created now are
  owned by the running reaction). -/
def inReaction (h : H P) : Bool := h.rx.isSome

/-- Step 6 and 7 of CreateStateProxy (sec-createstateproxy): a new state proxy for the target `t`,
  with [[Version]] a new source holding 0 and, for an array, a new source for `length`. `own` says
  whether the sources are owned by the running reaction (step 3 of sec-createsource). -/
def mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : M P (XJ P) := do
  let h ← getH
  let ver ← newSrc (.ver 0) own
  let srcs ← if arr then do
      let ls ← newSrc (.js (.prim (E.O.ofNat (tLen E h.objs t)))) own
      pure [(PKey.length, ls)]
    else pure []
  let h ← getH
  setH { h with prx := h.prx ++ [⟨t, srcs, ver, arr, if own then h.run else 0⟩] }
  pure (.prx h.prx.length)

/-- CreateStateProxy(value) (sec-createstateproxy): a new proxy for an object whose prototype is
  %Object.prototype% or %Array.prototype% (frozen or not, state.proxy.proxyable); any other value
  is returned as is (steps 1 to 5: primitives, state proxies and user Proxies over them, exports
  objects, other prototypes, built-in objects; state.proxy.non-proxyable, state.proxy.idempotent,
  state.proxy.idempotent-wrapper, state.proxy.component-exports). -/
def proxifyO (own : Bool) (v : XJ P) : M P (XJ P) := fun h =>
  if isStateProxy E v then M.pure v h else
  match kindOf E h.objs v with
  | some .plain => mkProxyO E own v false h
  | some .array => mkProxyO E own v true h
  | _ => M.pure v h

/-- CreateStateProxy(value) evaluated by the running reaction: the sources it creates are owned by
  the running reaction (step 3 of sec-createsource). -/
def proxify (v : XJ P) : M P (XJ P) := fun h => proxifyO E (inReaction h) v h

/-- Whether a source created now "as if by the reaction in which P was created" is owned by the
  running reaction: P was created by the same run (step 1 of sec-createpropertysource). -/
def ownAs (h : H P) (born : Nat) : Bool := inReaction h && decide (born = h.run) && decide (born ≠ 0)

/-! ### CreatePropertySource, CheckMutation -/

/-- Appends `(k, s)` to [[Sources]] of proxy `i` (step 2 of sec-createpropertysource). -/
def addSource (i : Nat) (k : PKey) (s : Nat) : M P Unit := fun h =>
  match prxAt h i with
  | some r => .ret (.ok () { h with prx := lset h.prx i { r with sources := r.sources ++ [(k, s)] } })
  | none => .ret (.ok () h)

/-- CreatePropertySource(P, key, value) (sec-createpropertysource): the source is created as if by
  the reaction in which the proxy was created, so it is an owned source of the running reaction
  exactly when the proxy was created by the same run. -/
def createProp (i : Nat) (k : PKey) (v : SV P) : M P Nat := fun h =>
  let own := match prxAt h i with
    | some r => ownAs h r.born
    | none => false
  M.bind (newSrc v own) (fun s => M.bind (addSource i k s) (fun _ => M.pure s)) h

/-- CheckMutation(source) (sec-checkmutation), in runes mode. -/
def checkMutation (s : Nat) : M P Unit := fun h =>
  match h.rx with
  | none => .ret (.ok () h)
  | some k =>
    if h.untrack = true ∧ k ≠ .eager then .ret (.ok () h)
    else if (k = .derived ∨ k = .block ∨ k = .eager) ∧ s ∉ h.owned then
      .ret (.err (.rt "state_unsafe_mutation") h)
    else .ret (.ok () h)

/-- The value of [[Version]] plus one (step 10.b of sec-stateproxyset). -/
def bumpV : SV P → SV P
  | .ver n => .ver (n + 1)
  | _ => .ver 1

/-- Set(P.[[Version]], the value of P.[[Version]] + 1) (sec-stateproxyset). -/
def bumpVersion (r : PR P) : M P Unit := do
  let v ← peekS r.version
  setS r.version (bumpV v)

/-- A JavaScript value read from a source (step 5.b of sec-stateproxyget: `~missing~` is
  `undefined`). -/
def decode : SV P → XJ P
  | .js v => v
  | _ => .undef

/-- The initial value of a property source for a key of the target (step 4.a of
  sec-stateproxyget, step 4.a.i of sec-stateproxyhas): CreateStateProxy(Get(target, key)) if the
  target has the key, `~missing~` otherwise. DEVIATION (spec defect reported in
  sec-annex-d-lean-state-ext): the spec evaluates this CreateStateProxy in the running reaction, so
  a nested object first read inside an effect gets sources owned by that effect, which the effect
  then does not depend on (`$effect(() => p.a.length)` would never re-run). The reference
  implementation creates it as if by the reaction in which P was created (`with_parent` in
  proxy.js), like the property source itself (sec-createpropertysource); the model does the same. -/
def initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : M P (SV P) :=
  if has then do
    let x ← tGet E t k t
    let x ← fun h => proxifyO E (ownAs h born) x h
    pure (.js x)
  else pure .missing

/-! ### The internal methods of a state proxy -/

/-- StateProxyGet(P, key, receiver) (sec-stateproxyget), with the proxy as receiver. -/
def pget (i : Nat) (k : PKey) : M P (XJ P) := fun h =>
  match prxAt h i with
  | none => M.pure .undef h
  | some r =>
    let ex := tHas E h.objs r.target k
    match srcOf r.sources k with
    | some s => M.bind (getS s) (fun v => M.pure (decode v)) h
    | none =>
      if !ex || tracked E h.objs r.target k then
        M.bind (initial E r.born r.target k ex) (fun init =>
          M.bind (createProp i k init) (fun s =>
            M.bind (getS s) (fun v => M.pure (decode v)))) h
      else tGet E r.target k (.prx i) h

/-- ToUint32 and ToNumber of the value assigned to `length` (steps 5.a to 5.d of
  sec-stateproxyset): each converts an object with ToPrimitive, which may run user code
  (`Env.toPrim`), so an object is converted twice, as by ArraySetLength (ECMA-262 10.4.2.4);
  `undefined` converts to `NaN` and throws the RangeError of step 5.c. -/
def toLen (v : XJ P) : M P Nat :=
  match v with
  | .prim p => if E.O.numIs p (E.O.toU32 p) then pure (E.O.toU32 p) else M.throw .rangeError
  | .undef => M.throw .rangeError
  | _ => do
    let p1 ← E.toPrim v
    let p2 ← E.toPrim v
    if E.O.numIs p2 (E.O.toU32 p1) then pure (E.O.toU32 p1) else M.throw .rangeError

/-- The integer value of the `length` source (sec-stateproxyset). -/
def lenOfSV : SV P → Nat
  | .js (.prim q) => E.O.toU32 q
  | _ => 0

/-- One iteration of step 5.g of sec-stateproxyset: index `n` is removed; the result tells
  whether `removed` becomes true. -/
def truncOne (i n : Nat) : M P Bool := fun h =>
  match prxAt h i with
  | none => M.pure false h
  | some r =>
    match srcOf r.sources (.idx n) with
    | some s => M.bind (peekS s) (fun v => M.bind (setS s .missing) (fun _ => M.pure (decide (v ≠ .missing)))) h
    | none =>
      if tHas E h.objs r.target (.idx n) then
        M.bind (createProp i (.idx n) .missing) (fun _ => M.pure true) h
      else M.pure false h

/-- Step 5.g of sec-stateproxyset for the indices of a list in ascending order. -/
def truncate (i : Nat) : List Nat → M P Bool
  | [] => pure false
  | n :: ns => do
    let a ← truncOne E i n
    let b ← truncate i ns
    pure (a || b)

/-- Steps 10.a of sec-stateproxyset: an array index at or beyond the length extends the length. -/
def extendLen (r : PR P) (k : PKey) : M P Unit :=
  match k, srcOf r.sources PKey.length with
  | .idx n, some ls =>
    if r.isArray then do
      let l ← peekS ls
      if n ≥ lenOfSV E l then setS ls (.js (.prim (E.O.ofNat (n + 1)))) else pure ()
    else pure ()
  | _, _ => pure ()

/-- Steps 6 to 11 of StateProxySet (sec-stateproxyset), after step 5, for the proxy `i` whose record
  was `r` at step 3, with `has` from step 4. -/
def psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : M P Unit := do
  let has ← match srcOf r.sources k with
    | none => do
      let h ← getH
      if !has0 || tracked E h.objs r.target k then do
        let s ← createProp i k (.js .undef)
        let pv ← proxify E v
        setS s (.js pv)
      pure has0
    | some s => do
      let old ← peekS s
      let pv ← proxify E v
      setS s (.js pv)
      pure (decide (old ≠ .missing))
  let h ← getH
  match tGop E h.objs r.target k with
  | some (.acc _ (some f) _ _) => do let _ ← E.fns f (.prx i) [v]; pure ()
  | _ => pure ()
  if !has then do
    let h ← getH
    match prxAt h i with
    | some r' => do extendLen E r' k; bumpVersion r'
    | none => pure ()

/-- StateProxySet(P, key, value, receiver) (sec-stateproxyset), with the proxy as receiver. -/
def pset (i : Nat) (k : PKey) (v : XJ P) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r =>
    (do
      checkMutation r.version
      let h ← getH
      let has0 := (tGop E h.objs r.target k).isSome || inhIgnored E h.objs r.target k
      if r.isArray = true ∧ k = PKey.length then do
        let n ← toLen E v
        let l ← match srcOf r.sources PKey.length with
          | some ls => peekS ls
          | none => pure .missing
        let removed ← truncate E i (List.range' n (lenOfSV E l - n))
        if removed then bumpVersion r else pure ()
        psetTail E i r k (.prim (E.O.ofNat n)) has0
      else psetTail E i r k v has0) h

/-- SameValue on values (ECMA-262 7.2.9): primitives by the oracle, objects by identity (sec-stateproxyset). -/
def sameValue : XJ P → XJ P → Bool
  | .prim p, .prim q => E.O.sameValue p q
  | a, b => match a, b with
    | .prim _, _ => false
    | _, .prim _ => false
    | a, b => decide (a = b)

/-- The [[Set]] internal method of a state proxy, as a Proxy object performs it: the trap, then the
  invariant of ECMA-262 10.5.9 for a non-configurable property of the target (a `TypeError`, after
  the trap's effects, state.proxy.set-non-writable). -/
def proxySet (i : Nat) (k : PKey) (v : XJ P) : M P Unit := do
  pset E i k v
  let h ← getH
  match prxAt h i with
  | some r => if E.inv.set (tGop E h.objs r.target k) v then pure () else M.throw .typeError
  | none => pure ()

/-- StateProxyHas(P, key) (sec-stateproxyhas). -/
def phas (i : Nat) (k : PKey) : M P Bool := fun h =>
  match prxAt h i with
  | none => M.pure false h
  | some r =>
    let hasT := tHas E h.objs r.target k
    M.bind (match srcOf r.sources k with
        | some s => M.bind (peekS s) (fun v => M.pure (decide (v ≠ .missing) || hasT))
        | none => M.pure hasT) (fun has h =>
      if (srcOf r.sources k).isSome || (inReaction h && (!has || tracked E h.objs r.target k)) then
        M.bind (match srcOf r.sources k with
            | some s => M.pure s
            | none => M.bind (initial E r.born r.target k has) (fun init => createProp i k init)) (fun s =>
          M.bind (getS s) (fun v => M.pure (if v = .missing then false else has))) h
      else M.pure has h) h

/-- StateProxyGetOwnProperty(P, key) (sec-stateproxygetownproperty), followed by the invariant of
  ECMA-262 10.5.5. -/
def pgop (i : Nat) (k : PKey) : M P (Option (Desc P)) := do
  let _ ← phas E i k
  let h ← getH
  match prxAt h i with
  | none => pure none
  | some r =>
    let d := tGop E h.objs r.target k
    let res ← match srcOf r.sources k with
      | some s => do
        let v ← getS s
        match v with
        | .missing => pure none
        | _ => match d with
          | some (.data _ w e c) => pure (some (.data (decode v) w e c))
          | _ => pure (some (.data (decode v) true true true))
      | none => pure d
    if E.inv.gop (tExt E r.target) d res then pure res else M.throw .typeError

/-- A property descriptor given to `Object.defineProperty`: the fields present (sec-stateproxydefineownproperty). -/
structure DIn (P : Type) where
  value : Option (XJ P)
  w : Option Bool := none
  e : Option Bool := none
  c : Option Bool := none
  accessor : Bool := false

/-- StateProxyDefineOwnProperty(P, key, desc) (sec-stateproxydefineownproperty), followed by the
  invariant of ECMA-262 10.5.6. -/
def pdefine (i : Nat) (k : PKey) (d : DIn P) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r =>
    match d.value with
    | none => M.throw (.rt "state_descriptors_fixed") h
    | some v =>
      if d.accessor ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false then
        M.throw (.rt "state_descriptors_fixed") h
      else (do
        if r.isArray = true ∧ k = PKey.length then pset E i k v
        else do
          checkMutation r.version
          let h ← getH
          let (s, has) ← match srcOf r.sources k with
            | none => do
              let has := (tGop E h.objs r.target k).isSome
              let s ← createProp i k (.js .undef)
              pure (s, has)
            | some s => do
              let old ← peekS s
              pure (s, decide (old ≠ SV.missing))
          let pv ← proxify E v
          setS s (.js pv)
          if !has then do
            let h ← getH
            match prxAt h i with
            | some r' => do extendLen E r' k; bumpVersion r'
            | none => pure ()
        let h ← getH
        if E.inv.define (tExt E r.target) (tGop E h.objs r.target k) v then pure () else M.throw .typeError) h

/-- StateProxyDelete(P, key) (sec-stateproxydelete), followed by the invariant of ECMA-262 10.5.10
  (state.proxy.delete-non-configurable). -/
def pdelete (i : Nat) (k : PKey) : M P Unit := fun h =>
  match prxAt h i with
  | none => M.pure () h
  | some r =>
    (do
      checkMutation r.version
      match srcOf r.sources k with
      | none => do
        let h ← getH
        if tHas E h.objs r.target k then do
          let _ ← createProp i k .missing
          bumpVersion r
      | some s => do
        setS s .missing
        bumpVersion r
      let h ← getH
      if E.inv.del (tExt E r.target) (tGop E h.objs r.target k) then pure () else M.throw .typeError) h

/-- The keys of a list whose source is present (step 3 and 4 of sec-stateproxyownkeys). -/
def presentKeys (r : PR P) (h : H P) : List PKey → M P (List PKey)
  | [] => pure []
  | k :: ks => do
    let keep ← match srcOf r.sources k with
      | none => pure true
      | some s => do let v ← peekS s; pure (decide (v ≠ .missing))
    let rest ← presentKeys r h ks
    pure (if keep then k :: rest else rest)

/-- The keys added through the proxy (step 4 of sec-stateproxyownkeys). -/
def addedKeys (h : H P) (t : XJ P) : List (PKey × Nat) → M P (List PKey)
  | [] => pure []
  | (k, s) :: l => do
    let v ← peekS s
    let rest ← addedKeys h t l
    pure (if v ≠ .missing ∧ (tGop E h.objs t k).isNone then k :: rest else rest)

/-- StateProxyOwnKeys(P) (sec-stateproxyownkeys), followed by the invariant of ECMA-262 10.5.11. -/
def pownKeys (i : Nat) : M P (List PKey) := fun h =>
  match prxAt h i with
  | none => M.pure [] h
  | some r =>
    (do
      let _ ← getS r.version
      let tk ← presentKeys r h (tKeys E h.objs r.target)
      let ak ← addedKeys E h r.target r.sources
      let res := tk ++ ak
      if E.inv.keys (tExt E r.target) (tDescs E h.objs r.target) res then pure res
      else M.throw .typeError) h

/-- StateProxySetPrototypeOf(P, V) (sec-stateproxysetprototypeof, state.proxy.prototype-fixed). -/
def psetProto (_i : Nat) : M P Unit := M.throw (.rt "state_prototype_fixed")

/-! ### State variables (sec-state-variables) -/

/-- `$state(v)` or `$state.raw(v)` (sec-state-variables): a new source holding
  CreateStateProxy(v), or `v` for `$state.raw`. Created in a reaction, it is an owned source. -/
def stateVar (raw : Bool) (v : XJ P) : M P Nat := do
  let pv ← if raw then pure v else proxify E v
  let h ← getH
  newSrc (.js pv) (inReaction h)

/-- An assignment to a state variable (sec-state-variables): Set(s, CreateStateProxy(v)). -/
def setVar (s : Nat) (raw : Bool) (v : XJ P) : M P Unit := do
  checkMutation s
  let pv ← if raw then pure v else proxify E v
  setS s (.js pv)

/-- A read of a state variable: Get(s) (sec-state-variables). -/
def getVar (s : Nat) : M P (XJ P) := do
  let v ← getS s
  pure (decode v)

/-- `untrack(fn)` (sec-untrack): runs `m` with Untracking true (step 2), then restores the previous
  Untracking (step 4) whether `m` completes normally or throws, and propagates its result or its
  exception (step 5, untrack.throws). -/
def untrack {α : Type} (m : M P α) : M P α := fun h =>
  (m { h with untrack := true }).bind (fun r => match r with
    | .ok a h' => .ret (.ok a { h' with untrack := h.untrack })
    | .err e h' => .ret (.err e { h' with untrack := h.untrack }))

/-! ### The internal methods of any value -/

/-- [[Get]] of a value: a state proxy or a user Proxy over one (forwarded), an ordinary object of
  the runtime or outside it (OrdinaryGet), and `undefined` for a value that is not an object (the
  properties of primitives are not modelled) (sec-stateproxyget). -/
def vGet (v : XJ P) (k : PKey) : M P (XJ P) :=
  match proxyOf E v with
  | some i => pget E i k
  | none => match v with
    | .ext _ => tGet E v k v
    | .ho _ => tGet E v k v
    | _ => pure .undef

/-- [[HasProperty]] of a value (sec-stateproxyhas). -/
def vHas (v : XJ P) (k : PKey) : M P Bool := fun h =>
  match proxyOf E v with
  | some i => phas E i k h
  | none => M.pure (tHas E h.objs v k) h

/-- [[Set]] of a value; only state proxies are written (assignments to other objects are not
  modelled) (sec-stateproxyset). -/
def vSet (v : XJ P) (k : PKey) (x : XJ P) : M P Unit :=
  match proxyOf E v with
  | some i => proxySet E i k x
  | none => pure ()

/-- [[Delete]] of a value (state proxies only) (sec-stateproxydelete). -/
def vDelete (v : XJ P) (k : PKey) : M P Unit :=
  match proxyOf E v with
  | some i => pdelete E i k
  | none => pure ()

/-- [[OwnPropertyKeys]] of a value (sec-stateproxyownkeys). -/
def vOwnKeys (v : XJ P) : M P (List PKey) := fun h =>
  match proxyOf E v with
  | some i => pownKeys E i h
  | none => M.pure (tKeys E h.objs v) h

/-- [[GetOwnProperty]] of a value (sec-stateproxygetownproperty). -/
def vGop (v : XJ P) (k : PKey) : M P (Option (Desc P)) := fun h =>
  match proxyOf E v with
  | some i => pgop E i k h
  | none => M.pure (tGop E h.objs v k) h

/-- Whether a property key is a String (EnumerableOwnProperties skips Symbols) (sec-stateproxyownkeys). -/
def PKey.isStr : PKey → Bool
  | .sym _ => false
  | _ => true

/-- EnumerableOwnProperties(O, key) (ECMA-262 7.3.23), what `Object.keys` returns: the String keys
  of [[OwnPropertyKeys]] whose [[GetOwnProperty]] is enumerable (sec-stateproxyownkeys). -/
def vKeys (v : XJ P) : M P (List PKey) := do
  let ks ← vOwnKeys E v
  let rec go : List PKey → M P (List PKey)
    | [] => pure []
    | k :: ks => do
      if k.isStr then do
        let d ← vGop E v k
        let rest ← go ks
        match d with
        | some (.data _ _ true _) => pure (k :: rest)
        | some (.acc _ _ true _) => pure (k :: rest)
        | _ => pure rest
      else go ks
  go ks

/-- IsArray of a value (ECMA-262 7.2.2): a proxy is an array when its target is
  (state.proxy.prototype). -/
def vIsArray (h : H P) (v : XJ P) : Bool :=
  match proxyOf E v with
  | some i => match prxAt h i with | some r => r.isArray | none => false
  | none => kindOf E h.objs v = some .array

/-- The kind of a value as Clone sees it: a proxy forwards [[GetPrototypeOf]] to its target
  (state.proxy.prototype). -/
def vKind (h : H P) (v : XJ P) : Option OKind :=
  match proxyOf E v with
  | some i => match prxAt h i with
    | some r => kindOf E h.objs r.target
    | none => none
  | none => kindOf E h.objs v

end SvelteReactivity.StateExt
