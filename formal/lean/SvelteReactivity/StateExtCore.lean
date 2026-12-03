/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the value domain, the memory and the
  programs of the second model of state proxies, which runs inside the reactions of the machine of
  `Theorems.lean`.

  The first model (`ValuesProxy.lean`) performs proxy operations only at the top level and its
  targets are lists of data properties. This model:
  * describes the objects that exist outside the runtime (the targets of proxies, frozen objects,
    objects with accessors, inherited and symbol keys, `Map`, `Set`, `Date`, `EventTarget`, class
    instances, objects with `toJSON`...) by an oracle (`TOracle`) whose answers are those of the
    ordinary internal methods of ECMA-262 (OrdinaryGetOwnProperty, HasProperty, [[IsExtensible]],
    [[OwnPropertyKeys]]); ECMAScript itself is never formalized, and the laws that a theorem needs
    are its hypotheses (`TLaws`);
  * writes the operations as programs (`Prg`) whose only effects on the machine are Get (tracked),
    an untracked look at a source, and Set, and whose state (`H`: the [[Sources]] of every proxy,
    the objects created by the runtime, the next source, ActiveReaction, Untracking and the owned
    sources) is the value of one source of the machine, the **memory cell** (source `0`), which
    programs read untracked and write back when they end. So a reaction whose function performs
    proxy operations is an effect of the machine like any other (`StateExtMachine.lean`).

  Clause references: sec-state-proxy-records, sec-createstateproxy, sec-createpropertysource,
  sec-createsource, sec-reactivity-owned-sources, sec-checkmutation, sec-get, sec-set,
  sec-internalset, sec-untrack.
-/
import SvelteReactivity.ValuesMachine

namespace SvelteReactivity.StateExt

open SvelteReactivity

/-- A property key (sec-state-proxy-records): an array index (the String `ToString(n)`), any other
  String, or a Symbol (by identity). -/
inductive PKey where
  | idx (n : Nat)
  | str (s : String)
  | sym (n : Nat)
  deriving DecidableEq, Repr

/-- The key `"length"` (sec-stateproxyset). -/
def PKey.length : PKey := .str "length"

/-- A JavaScript value (sec-reactivity-equality): `undefined`, a primitive of the oracle, an object
  that exists outside the runtime (`ext a`, described by `TOracle`), a state proxy (`prx i`, the
  `i`-th proxy that the runtime created, sec-createstateproxy), or an ordinary object that the
  runtime or the program created (`ho i`: an object or array literal, a copy made by
  `$state.snapshot`, sec-snapshot-clone). Objects are compared by identity
  (reactivity.equality.object-identity): two values denote the same object exactly when they are
  equal, so a proxy is never its target (state.proxy.identity). -/
inductive XJ (P : Type) where
  | undef
  | prim (p : P)
  | ext (a : Nat)
  | prx (i : Nat)
  | ho (i : Nat)
  deriving DecidableEq, Repr

/-- A property descriptor (ECMA-262 6.2.6): a data property with [[Value]], [[Writable]],
  [[Enumerable]], [[Configurable]], or an accessor property whose getter and setter are user
  functions (by number, `Env.fns`) (sec-istrackedownproperty). -/
inductive Desc (P : Type) where
  | data (v : XJ P) (w e c : Bool)
  | acc (get set : Option Nat) (e c : Bool)
  deriving DecidableEq, Repr

/-- The kind of an object outside the runtime, as far as CreateStateProxy (steps 2 to 5 of
  sec-createstateproxy) and Clone (steps 1.b to 1.g and 2 of sec-snapshot-clone) distinguish it:
  * `plain`: prototype %Object.prototype%; `array`: an Array exotic object whose prototype is
    %Array.prototype% (both proxyable, state.proxy.proxyable, frozen or not);
  * `map`, `set`: `%Map%.prototype` or `%Set%.prototype` on the prototype chain (state.snapshot.map-set-detection);
  * `date`: has [[DateValue]]; `eventTarget`: an EventTarget (a DOM node);
  * `exports`: the exports object of a component instance (step 3);
  * `wrapper i`: a user Proxy whose target is the state proxy `i` and whose handler has no `has`
    trap (sec-isstateproxy: IsStateProxy is true, state.proxy.idempotent-wrapper);
  * `other`: any other object (class instances, `Object.create(null)`, functions, typed arrays, errors). -/
inductive OKind where
  | plain
  | array
  | map
  | set
  | date
  | eventTarget
  | exports
  | wrapper (i : Nat)
  | other
  deriving DecidableEq, Repr

/-- The objects outside the runtime, an oracle of ECMA-262 answers (sec-annex-d-lean-state-ext). The
  runtime never writes them (state.proxy.target-unchanged), so the answers are fixed.
  * `gop a k`: OrdinaryGetOwnProperty(a, k);
  * `has a k`: HasProperty(a, k), along the prototype chain;
  * `inh a k`: the descriptor of `k` on the first object of the prototype chain of `a` that has it
    as an own property, when `a` does not (step 4 of sec-inheritedwriteignored);
  * `ext a`: [[IsExtensible]]; `keys a`: [[OwnPropertyKeys]] in order;
  * `kind a`: see `OKind`; `toJSON a`: the user function that Get(a, "toJSON") returns, if it is
    callable (step 1.g of sec-snapshot-clone);
  * `entries a`: the keys and values of a `Map` or the elements of a `Set` (step 1.b, 1.c);
  * `clone a`: StructuredClone(a) of HTML: `none` if it throws (DataCloneError, step 4), otherwise
    whether it succeeds (its result is a new object of the oracle, `cloneOf a`, step 3);
  * `cloneOf a`: the address of that result;
  * `objProto`, `arrProto`: %Object.prototype% and %Array.prototype%, the prototypes of the
    ordinary objects that the runtime creates. -/
structure TOracle (P : Type) where
  gop : Nat → PKey → Option (Desc P)
  has : Nat → PKey → Bool
  inh : Nat → PKey → Option (Desc P)
  ext : Nat → Bool
  keys : Nat → List PKey
  kind : Nat → OKind
  toJSON : Nat → Option Nat
  entries : Nat → List (XJ P)
  clone : Nat → Bool
  cloneOf : Nat → Nat
  objProto : Nat
  arrProto : Nat

/-- The laws of ordinary objects that the theorems use (ECMA-262 10.1): an own property is a
  property, an inherited descriptor exists exactly for a property that is not own, and the own keys
  are those with a descriptor, without repetition. Hypotheses, never axioms (sec-annex-d-lean-state-ext). -/
structure TLaws {P : Type} (T : TOracle P) : Prop where
  own_has : ∀ a k d, T.gop a k = some d → T.has a k = true
  inh_iff : ∀ a k, (T.inh a k).isSome = true ↔ (T.has a k = true ∧ T.gop a k = none)
  keys_iff : ∀ a k, k ∈ T.keys a ↔ (T.gop a k).isSome = true

/-- The answers of ECMAScript about primitives (an oracle, sec-annex-d-lean-values): those of
  `Values.PrimOracle`, plus ToUint32 and ToNumber of steps 5.a and 5.b of sec-stateproxyset
  separately (`toU32 p` is ToUint32(p) as a natural number; `numIs p n` tells whether ToNumber(p)
  is the Number `n`), SameValue for the invariants of Proxy objects (ECMA-262 10.5), and whether a
  primitive is a Symbol (which StructuredClone cannot copy, step 4 of sec-snapshot-clone). -/
structure POracle (P : Type) where
  strictEq : P → P → Bool
  sameValue : P → P → Bool
  ofNat : Nat → P
  toU32 : P → Nat
  numIs : P → Nat → Bool
  isSymbol : P → Bool

/-- An exception (sec-reactivity-error-operations): a JavaScript `TypeError` or `RangeError`, or a runtime
  error of Svelte with its code (Annex C). -/
inductive Err where
  | typeError
  | rangeError
  | rt (code : String)
  deriving DecidableEq, Repr

/-- [[ActiveReaction]] while a program runs (sec-checkmutation, sec-reactivity-effect-kinds): no
  reaction, an effect that may write (`user`, `pre`, `render`), a block effect, a derived, or an
  eager effect (`$inspect`). -/
inductive RK where
  | effect
  | block
  | derived
  | eager
  deriving DecidableEq, Repr

/-- A state proxy record (sec-state-proxy-records): [[Target]] (an object outside the runtime or an
  ordinary object of the runtime), [[Sources]], [[Version]], [[IsArray]], and the run of a reaction
  that created it (`born`, for step 1 of sec-createpropertysource; `0` outside reactions). -/
structure PR (P : Type) where
  target : XJ P
  sources : List (PKey × Nat)
  version : Nat
  isArray : Bool
  born : Nat
  deriving DecidableEq, Repr

/-- An object that the runtime or the program created (sec-snapshot-clone):
  * `ord arr props len`: an ordinary object (`arr` false) or array, prototype %Object.prototype% or
    %Array.prototype%, extensible, whose own properties are writable, enumerable, configurable data
    properties in [[OwnPropertyKeys]] order, and, for an array, `length`;
  * `mapOf v`, `setOf v`: `new Map(v)`, `new Set(v)` (step 1.b, 1.c): the entries of `v`;
  * `dateOf a`: a new `Date` with the time value of `a` (step 1.f). -/
inductive HObj (P : Type) where
  | ord (arr : Bool) (props : List (PKey × XJ P)) (len : Nat)
  | mapOf (v : XJ P)
  | setOf (v : XJ P)
  | dateOf (a : Nat)
  deriving DecidableEq, Repr

mutual
/-- The value of a source of the machine: a JavaScript value, `~missing~`
  (sec-state-proxy-records), the integer of a [[Version]], or, for the memory cell only, the
  memory; `~unset~` for a source that the machine has never written. -/
inductive SV (P : Type) where
  | js (v : XJ P)
  | missing
  | ver (n : Nat)
  | mem (h : H P)
  | unset

/-- The memory of the runtime (sec-state-proxy-records), kept in the memory cell:
  * `prx`: the state proxies, by number; `objs`: the objects created by the runtime;
  * `nsrc`: the number of the next source (sec-createsource);
  * `rx`: ActiveReaction (`none`: null); `run`: the number of its run (each run of a reaction has
    a new one, sec-updatereaction); `untrack`: Untracking (sec-untrack);
  * `owned`: the owned sources of the run (sec-reactivity-owned-sources);
  * `warns`: the runtime warnings emitted (Annex C, development mode);
  * `log`: instrumentation (not in the specification): what the programs of the executable model
    print, in order (`console.log`);
  * `inits`: the initial value of each source created by the runtime (sec-createsource). The
    machine has no CreateSource: a source that the machine has never written holds `~unset~`, and
    its value is its initial value here. -/
structure H (P : Type) where
  prx : List (PR P)
  objs : List (HObj P)
  nsrc : Nat
  rx : Option RK
  run : Nat
  untrack : Bool
  owned : List Nat
  warns : List String
  log : List String
  inits : List (Nat × SV P)
end

mutual
/-- Decidable equality of values (structural) (sec-reactivity-equality). -/
def SV.decEq {P : Type} [DecidableEq P] : (a b : SV P) → Decidable (a = b)
  | .js x, .js y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (SV.js.inj e))
  | .missing, .missing => isTrue rfl
  | .ver n, .ver m => if h : n = m then isTrue (h ▸ rfl) else isFalse (fun e => h (SV.ver.inj e))
  | .mem x, .mem y => match H.decEq x y with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (SV.mem.inj e))
  | .unset, .unset => isTrue rfl
  | .js _, .missing | .js _, .ver _ | .js _, .mem _ | .js _, .unset => isFalse (by intro e; cases e)
  | .missing, .js _ | .missing, .ver _ | .missing, .mem _ | .missing, .unset => isFalse (by intro e; cases e)
  | .ver _, .js _ | .ver _, .missing | .ver _, .mem _ | .ver _, .unset => isFalse (by intro e; cases e)
  | .mem _, .js _ | .mem _, .missing | .mem _, .ver _ | .mem _, .unset => isFalse (by intro e; cases e)
  | .unset, .js _ | .unset, .missing | .unset, .ver _ | .unset, .mem _ => isFalse (by intro e; cases e)

/-- Decidable equality of memories (structural) (sec-reactivity-equality). -/
def H.decEq {P : Type} [DecidableEq P] : (a b : H P) → Decidable (a = b)
  | ⟨p1, o1, n1, r1, u1, t1, w1, a1, l1, i1⟩, ⟨p2, o2, n2, r2, u2, t2, w2, a2, l2, i2⟩ =>
    if h : p1 = p2 ∧ o1 = o2 ∧ n1 = n2 ∧ r1 = r2 ∧ u1 = u2 ∧ t1 = t2 ∧ w1 = w2 ∧ a1 = a2 ∧ l1 = l2 then
      match initsDecEq i1 i2 with
      | isTrue hi => isTrue (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rw [hi])
      | isFalse hi => isFalse (fun e => hi (H.mk.inj e).2.2.2.2.2.2.2.2.2)
    else isFalse (fun e => by
      have := H.mk.inj e
      exact h ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1⟩)

/-- Decidable equality of the initial values (sec-reactivity-equality). -/
def initsDecEq {P : Type} [DecidableEq P] : (a b : List (Nat × SV P)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | (n, x) :: l, (m, y) :: l' =>
    if hn : n = m then
      match SV.decEq x y, initsDecEq l l' with
      | isTrue hx, isTrue hl => isTrue (by rw [hn, hx, hl])
      | isFalse hx, _ => isFalse (fun e => hx (Prod.mk.inj (List.cons.inj e).1).2)
      | _, isFalse hl => isFalse (fun e => hl (List.cons.inj e).2)
    else isFalse (fun e => hn (Prod.mk.inj (List.cons.inj e).1).1)
end

instance {P : Type} [DecidableEq P] : DecidableEq (SV P) := SV.decEq
instance {P : Type} [DecidableEq P] : DecidableEq (H P) := H.decEq

instance {P : Type} : Inhabited (SV P) := ⟨.missing⟩

/-- The memory cell: source `0` (sec-annex-d-lean-state-ext). Every other source that the runtime
  creates is numbered from `1`. -/
def cell : Nat := 0

/-- A program over the sources of the machine: Get (tracked, sec-get), an untracked look at the
  value of a source (Get with Untracking true, or the value of a source as the algorithms say "the
  value of s"), and Set (sec-set). -/
inductive Prg (S α : Type) where
  | ret (a : α)
  | get (s : Nat) (k : S → Prg S α)
  | peek (s : Nat) (k : S → Prg S α)
  | set (s : Nat) (v : S) (k : Prg S α)

namespace Prg
variable {S α β : Type}

/-- Sequencing of programs (sec-get). -/
def bind : Prg S α → (α → Prg S β) → Prg S β
  | ret a, f => f a
  | get s k, f => get s (fun v => bind (k v) f)
  | peek s k, f => peek s (fun v => bind (k v) f)
  | set s v k, f => set s v (bind k f)

/-- An operation on sources, as a program performs it (sec-get, sec-set). -/
inductive Act (S : Type) where
  | get (s : Nat)
  | peek (s : Nat)
  | set (s : Nat) (v : S)
  deriving DecidableEq, Repr

/-- The run of a program on the values `σ` of the sources: each Get and look returns the current
  value, and each Set changes the value unless `eq` (the [[Equals]] of the source, step 1 of
  sec-internalset) finds it equal. The result, the operations performed, and the values at the end. -/
def exec (eq : Nat → S → S → Bool) (σ : Nat → S) : Prg S α → α × List (Act S) × (Nat → S)
  | ret a => (a, [], σ)
  | get s k => let r := exec eq σ (k (σ s)); (r.1, .get s :: r.2.1, r.2.2)
  | peek s k => let r := exec eq σ (k (σ s)); (r.1, .peek s :: r.2.1, r.2.2)
  | set s v k =>
    let σ' := if eq s v (σ s) = true then σ else fset σ s v
    let r := exec eq σ' k; (r.1, .set s v :: r.2.1, r.2.2)

/-- The sources that a run of a program reads with Get (tracked), in order (sec-get). -/
def Act.tracked : List (Act S) → List Nat
  | [] => []
  | .get s :: l => s :: tracked l
  | _ :: l => tracked l

/-- The sources that a run of a program writes, in order (sec-set). -/
def Act.written : List (Act S) → List Nat
  | [] => []
  | .set s _ :: l => s :: written l
  | _ :: l => written l

/-- A program compiled to the function of an effect of the machine (sec-updatereaction): Get is a
  tracked read, a look is a read inside `untrack`, Set is a write, and the result is given to
  `fin`. -/
def toEff (fin : α → Eff S) : Prg S α → Eff S
  | ret a => fin a
  | get s k => .read (.src s) (fun v => toEff fin (k v))
  | peek s k => .readU (.src s) (fun v => toEff fin (k v))
  | set s v k => .write s v (toEff fin k)

/-- Every result a program can return, for every answer to its reads, satisfies `Q` (sec-annex-d-lean-state-ext). -/
def All (Q : α → Prop) : Prg S α → Prop
  | ret a => Q a
  | get _ k => ∀ v, All Q (k v)
  | peek _ k => ∀ v, All Q (k v)
  | set _ _ k => All Q k

theorem All.bind {Q : α → Prop} {R : β → Prop} {f : α → Prg S β}
    (hf : ∀ a, Q a → All R (f a)) : ∀ (p : Prg S α), All Q p → All R (p.bind f)
  | ret _, h => hf _ h
  | get _ k, h => fun v => All.bind hf (k v) (h v)
  | peek _ k, h => fun v => All.bind hf (k v) (h v)
  | set _ _ k, h => All.bind hf k h

/-- Every source that a program reads or writes, on every path, satisfies `R` (`Reads`) (sec-annex-d-lean-state-ext). -/
def Touches (R : Nat → Prop) : Prg S α → Prop
  | ret _ => True
  | get s k => R s ∧ ∀ v, Touches R (k v)
  | peek s k => R s ∧ ∀ v, Touches R (k v)
  | set s _ k => R s ∧ Touches R k

end Prg

/-- The result of an operation on the memory: a value and the memory after it, or an exception and
  the memory when it was thrown (the effects performed before the exception stay, as in ECMA-262) (sec-reactivity-error-operations). -/
inductive Res (P α : Type) where
  | ok (a : α) (h : H P)
  | err (e : Err) (h : H P)

/-- An operation of the runtime: from a memory, a program over the sources whose result is a `Res` (sec-state-proxy-records). -/
abbrev M (P α : Type) : Type := H P → Prg (SV P) (Res P α)

namespace M
variable {P α β : Type}

/-- An operation that returns `a` and changes nothing (sec-annex-d-lean-state-ext). -/
def pure (a : α) : M P α := fun h => .ret (.ok a h)

/-- Sequencing of operations: an exception stops the sequence and propagates with the memory at
  the time it was thrown (sec-reactivity-error-operations). -/
def bind (m : M P α) (f : α → M P β) : M P β := fun h =>
  (m h).bind (fun r => match r with
    | .ok a h' => f a h'
    | .err e h' => .ret (.err e h'))

instance : Monad (M P) where
  pure := M.pure
  bind := M.bind

/-- Throws an exception (sec-reactivity-error-operations). -/
def throw (e : Err) : M P α := fun h => .ret (.err e h)

/-- The memory (sec-state-proxy-records). -/
def getH : M P (H P) := fun h => .ret (.ok h h)

/-- Replaces the memory (sec-state-proxy-records). -/
def setH (h' : H P) : M P Unit := fun _ => .ret (.ok () h')

/-- The initial value of a source created by the runtime (sec-createsource). -/
def initOf {P : Type} : List (Nat × SV P) → Nat → SV P
  | [], _ => .unset
  | (n, v) :: l, s => if n = s then v else initOf l s

/-- The value of a source: the value the machine holds, or, if the machine has never written it,
  its initial value (sec-createsource). -/
def resolve (h : H P) (s : Nat) (v : SV P) : SV P :=
  match v with
  | .unset => initOf h.inits s
  | v => v

/-- Get(s) (sec-get): tracked, unless Untracking is true or `s` is an owned source of the running
  reaction (reactivity.owned.effect-sync, reactivity.owned.derived), when it records nothing (an
  untracked look). Outside reactions a Get records nothing either; the machine does that itself. -/
def getS (s : Nat) : M P (SV P) := fun h =>
  if h.untrack = true ∨ s ∈ h.owned then .peek s (fun v => .ret (.ok (resolve h s v) h))
  else .get s (fun v => .ret (.ok (resolve h s v) h))

/-- The value of a source, without recording a dependency (the algorithms' "the value of s") (sec-get). -/
def peekS (s : Nat) : M P (SV P) := fun h => .peek s (fun v => .ret (.ok (resolve h s v) h))

/-- InternalSet(s, v) (sec-internalset), without CheckMutation. A source that the machine has never
  written holds its initial value: writing the same value is not a change (step 1; the comparison
  is structural, see the simplifications), and nothing is written. The algorithms only set sources
  that exist (sec-createsource): a number at or above the next source names no source yet, and its
  Set is not performed (a guard of the model, which never applies to the sources of the records of
  a well-formed memory, `WF.srcs`; it keeps the sources that CreateSource will create untouched,
  `FreshOp.setS`). -/
def setS [DecidableEq P] (s : Nat) (v : SV P) : M P Unit := fun h =>
  .peek s (fun cur =>
    if s < h.nsrc ∧ ¬ (cur = .unset ∧ resolve h s cur = v) then .set s v (.ret (.ok () h))
    else .ret (.ok () h))

/-- CreateSource(v) (sec-createsource): a new source numbered `nsrc`, with the initial value `v`
  (in `inits`; the machine is not written); `own` tells whether step 3 makes it an owned source of
  the running reaction (and step 1 of sec-createpropertysource for the sources of a proxy created
  by another run). -/
def newSrc (v : SV P) (own : Bool) : M P Nat := fun h =>
  .ret (.ok h.nsrc { h with
    nsrc := h.nsrc + 1
    owned := if own then h.owned ++ [h.nsrc] else h.owned
    inits := h.inits ++ [(h.nsrc, v)] })

end M

/-- The invariants of the internal methods of Proxy exotic objects (ECMA-262 10.5), which the
  [[Set]], [[Delete]], [[OwnPropertyKeys]], [[GetOwnProperty]] and [[DefineOwnProperty]] of a
  Proxy object check after the trap returns, and which throw a `TypeError` when they fail
  (state.proxy.set-non-writable, state.proxy.delete-non-configurable). They are ECMAScript, so
  they are a parameter: each tells whether the check passes, from [[IsExtensible]] of the target,
  the target's own descriptor(s), and the trap's result.
  * `set td v`: [[Set]] steps 9 to 11 for the target descriptor `td` and the assigned value `v`;
  * `del ext td`: [[Delete]] steps 10 to 13;
  * `keys ext tds res`: [[OwnPropertyKeys]] steps 9 to 23, for the target's keys with their
    descriptors and the trap's list;
  * `gop ext td res`: [[GetOwnProperty]] steps 9 to 17;
  * `define ext td v`: [[DefineOwnProperty]] steps 14 to 16 for a descriptor with only a [[Value]]
    field (the only kind that the trap accepts, step 1 of sec-stateproxydefineownproperty). -/
structure PInv (P : Type) where
  set : Option (Desc P) → XJ P → Bool
  del : Bool → Option (Desc P) → Bool
  keys : Bool → List (PKey × Desc P) → List PKey → Bool
  gop : Bool → Option (Desc P) → Option (Desc P) → Bool
  define : Bool → Option (Desc P) → XJ P → Bool

/-- The context of the operations: the oracles, development mode, and the user functions (getters,
  setters, `toJSON`, and ToPrimitive of objects) as operations of the runtime that receive `this`
  and their arguments. ToPrimitive (ECMA-262 7.1.1, which calls `valueOf` or `toString`) of an
  object is `toPrim`: an operation that may read state and returns a primitive, or throws (sec-annex-d-lean-state-ext). -/
structure Env (P : Type) where
  O : POracle P
  T : TOracle P
  dev : Bool
  fns : Nat → XJ P → List (XJ P) → M P (XJ P)
  toPrim : XJ P → M P P
  inv : PInv P


end SvelteReactivity.StateExt
