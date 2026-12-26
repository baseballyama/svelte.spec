/-
  Annex D.1, package 04-state-07: which values CreateStateProxy returns unchanged (sec-createstateproxy).

  * `createSP`, `proxifyO_steps`: CreateStateProxy written step by step over the structure of the objects (HasProperty of
    the marker, the exports object, the prototype, IsArray) is `StateExt.proxifyO`, which the machine runs.
  * `kept_iff`: it returns its argument, and does nothing, exactly when the argument is not proxyable (`Proxyable`).
  * `non_proxyable` (req state.proxy.non-proxyable), `exports_kept` (req state.proxy.component-exports), `proxy_kept` (req
    state.proxy.idempotent), `wrapper_kept`, `wrapper_nested`, `wrapper_plain` (req state.proxy.idempotent-wrapper).
  * `Made`, `made`: what a call with a proxyable value makes.

  Clause references: sec-isstateproxy, sec-createstateproxy.
-/
import SvelteReactivity.Pkg04State07

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {P : Type}

namespace Heap
variable {K : Heap P}

/-- What the theorems need of the objects outside the runtime: they were created one after the other, and an object in which
  HasProperty does not find the marker is an object outside the runtime, or a user Proxy around one (the model has no user
  Proxy whose `has` trap denies the marker around a state proxy). -/
structure Ok (K : Heap P) : Prop where
  layered : K.Layered
  traps : ∀ a, K.mark a = .no → ∃ b, K.strip a = .ext b

theorem mark_prx {a i : Nat} (h : (K a).pxy = some (.prx i, none)) : K.mark a = .at i := by
  unfold mark; rw [h]

theorem mark_ext {a b : Nat} (hb : b < a) (h : (K a).pxy = some (.ext b, none)) : K.mark a = K.mark b := by
  conv => lhs; unfold mark
  rw [h]; simp only [hb, dite_true]

theorem mark_trap {a : Nat} {t : XJ P} {b : Bool} (h : (K a).pxy = some (t, some b)) : K.mark a = if b then .yes else .no := by
  conv => lhs; unfold mark
  rw [h]

theorem strip_self {a : Nat} (h : (K a).pxy = none) : K.strip a = .ext a := by
  unfold strip; rw [h]

theorem strip_ext {a b : Nat} {t : Option Bool} (hb : b < a) (h : (K a).pxy = some (.ext b, t)) : K.strip a = K.strip b := by
  conv => lhs; unfold strip
  rw [h]; simp only [hb, dite_true]

theorem mem_find : ∀ (l : List (PKey × Desc P)) (k : PKey), k ∈ l.map (·.1) ↔ (Pkg04State06.find l k).isSome = true
  | [], k => by simp [Pkg04State06.find]
  | (a, d) :: l, k => by
    have := mem_find l k
    unfold Pkg04State06.find
    by_cases h : a = k
    · simp [h]
    · simp only [List.map_cons, List.mem_cons, Ne.symm h, false_or, h, ite_false]; exact this

theorem chain_own {a : Nat} {k : PKey} {d : Desc P} (h : K.gop a k = some d) : K.chain a k = some d := by
  unfold chain; rw [h]

/-- These objects have the laws of ECMA-262 that the theorems of `StateExt` assume of the oracle. -/
theorem laws (K : Heap P) : TLaws K.toT where
  own_has := fun a k d h => by
    show (K.chain a k).isSome = true
    rw [chain_own h]; rfl
  inh_iff := fun a k => by
    show (if (K.gop a k).isSome then none else K.chain a k).isSome = true ↔ (K.chain a k).isSome = true ∧ K.gop a k = none
    cases h : K.gop a k with
    | none => simp
    | some d => simp
  keys_iff := fun a k => by
    show k ∈ K.keys a ↔ (K.gop a k).isSome = true
    unfold keys gop
    split
    · rename_i b hb
      rw [← mem_find]
      simp only [List.map_append, List.mem_append, List.mem_map, List.mem_filter]
      constructor
      · rintro (⟨p, ⟨h1, _⟩, h2⟩ | ⟨p, ⟨h1, _⟩, h2⟩) <;> exact ⟨p, h1, h2⟩
      · rintro ⟨p, h1, h2⟩
        cases h : (match p.1 with | .idx _ => true | _ => false) with
        | true => exact .inl ⟨p, ⟨h1, h⟩, h2⟩
        | false => exact .inr ⟨p, ⟨h1, by revert h; cases p.1 <;> simp⟩, h2⟩
    · rename_i hb
      simp

end Heap

variable [DecidableEq P] {E : Env P} {K : Heap P}

/-! ### The algorithm of the specification -/

/-- Step 2 of sec-createstateproxy: IsStateProxy (sec-isstateproxy), HasProperty of the marker key. -/
def isStateP (K : Heap P) : XJ P → Bool
  | .prx _ => true
  | .ext a => K.mark a != .no
  | _ => false

/-- Whether a value has [[Call]]. -/
def callable (K : Heap P) : XJ P → Bool
  | .ext a => K.call a
  | _ => false

/-- Step 3 of sec-createstateproxy. -/
def isExports (K : Heap P) : XJ P → Bool
  | .ext a => (K a).comp
  | _ => false

/-- CreateStateProxy(value) as sec-createstateproxy writes it. Functions are returned, as req state.proxy.non-proxyable
  requires, also with one of the two prototypes. -/
def createSP (E : Env P) (K : Heap P) (own : Bool) (v : XJ P) : M P (XJ P) := fun h =>
  if isObj v = false then M.pure v h
  else if isStateP K v = true then M.pure v h
  else if isExports K v = true then M.pure v h
  else if callable K v = true ∨ Heap.proxyableProto (K.getProto h v) = false then M.pure v h
  else mkProxyO E own v (K.isArray h v) h

theorem mark_beq (a : Nat) : (K.mark a != .no) = false ↔ K.mark a = .no := by
  cases K.mark a <;> simp

theorem getProto_ext (hK : K.Ok) {a : Nat} (hm : K.mark a = .no) (h : H P) :
    K.getProto h (.ext a) = K.proto a ∧ K.isArray h (.ext a) = K.isArr a := by
  obtain ⟨b, hb⟩ := hK.traps a hm
  simp only [Heap.getProto, Heap.isArray, Heap.proto, Heap.isArr, Heap.base, hb, Heap.protoO, Heap.arrO, and_self]

/-- **The machine runs sec-createstateproxy**: `proxifyO`, over the kinds that the structure of the objects gives, is the
  algorithm of the specification. -/
theorem proxifyO_steps (hT : E.T = K.toT) (hK : K.Ok) (own : Bool) (v : XJ P) (h : H P) :
    proxifyO E own v h = createSP E K own v h := by
  cases v with
  | undef => rfl
  | prim p => rfl
  | prx i => rfl
  | ho i =>
    unfold proxifyO createSP
    rcases hh : h.objs[i]? with _ | o
    · simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, Heap.getProto, Heap.isArray, Heap.base, Heap.protoO, Heap.arrO, hh, Heap.proxyableProto]
    · cases o with
      | ord arr props len =>
        cases arr <;> simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, Heap.getProto, Heap.isArray, Heap.base, Heap.protoO, Heap.arrO, hh, Heap.proxyableProto]
      | _ => simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, Heap.getProto, Heap.isArray, Heap.base, Heap.protoO, Heap.arrO, hh, Heap.proxyableProto]
  | ext a =>
    unfold proxifyO createSP
    cases hm : K.mark a with
    | «at» i => simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, hT, Heap.toT, Heap.kind, hm]
    | yes => simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, hT, Heap.toT, Heap.kind, hm]
    | no =>
      obtain ⟨h1, h2⟩ := getProto_ext hK hm h
      cases h3 : K.call a <;> cases h4 : (K a).comp <;> cases h5 : Heap.proxyableProto (K.proto a) <;> cases h6 : K.isArr a <;>
        simp [isStateProxy, isStateP, isExports, callable, isObj, kindOf, hT, Heap.toT, Heap.kind, hm, h1, h2, h3, h4, h5, h6]

/-! ### Which values are returned unchanged -/

/-- CreateStateProxy(v) returns `v` and does nothing, in every memory and whichever reaction runs. -/
def Kept (E : Env P) (v : XJ P) : Prop := ∀ (own : Bool) (h : H P), proxifyO E own v h = .ret (.ok v h)

/-- The values that CreateStateProxy proxies: an object that is no state proxy, no exports object and no function, and whose
  prototype is %Object.prototype% or %Array.prototype% (steps 1 to 5 of sec-createstateproxy). -/
structure Proxyable (K : Heap P) (h : H P) (v : XJ P) : Prop where
  obj : isObj v = true
  mark : isStateP K v = false
  exports : isExports K v = false
  call : callable K v = false
  proto : Heap.proxyableProto (K.getProto h v) = true

theorem proxify_kept {v : XJ P} (hv : Kept E v) (h : H P) : proxify E v h = .ret (.ok v h) := hv _ h

theorem createSP_kept {own : Bool} {v : XJ P} {h : H P} (hn : ¬ Proxyable K h v) : createSP E K own v h = .ret (.ok v h) := by
  unfold createSP
  by_cases h1 : isObj v = false
  · simp only [h1, ite_true]; rfl
  by_cases h2 : isStateP K v = true
  · simp only [h1, h2, ite_true, ite_false]; rfl
  by_cases h3 : isExports K v = true
  · simp only [h1, h2, h3, ite_true, ite_false]; rfl
  by_cases h4 : callable K v = true ∨ Heap.proxyableProto (K.getProto h v) = false
  · simp only [h1, h2, h3, h4, ite_true, ite_false]; rfl
  · have h5 : callable K v = false := by cases hc : callable K v; rfl; exact absurd (.inl hc) h4
    have h6 : Heap.proxyableProto (K.getProto h v) = true := by
      cases hc : Heap.proxyableProto (K.getProto h v); exact absurd (.inr hc) h4; rfl
    exact absurd ⟨by simpa using h1, by simpa using h2, by simpa using h3, h5, h6⟩ hn

/-- What CreateStateProxy(v) makes of a proxyable value: a state proxy with the next number, whose [[Target]] is `v` and
  whose sources are new; nothing else changes (steps 6 and 7 of sec-createstateproxy). -/
structure Made (K : Heap P) (own : Bool) (v : XJ P) (h h' : H P) (r : PR P) : Prop where
  prx : h'.prx = h.prx ++ [r]
  target : r.target = v
  isArray : r.isArray = K.isArray h v
  version : r.version = h.nsrc
  sources : r.sources = if r.isArray then [(PKey.length, h.nsrc + 1)] else []
  born : r.born = if own then h.run else 0
  nsrc : h'.nsrc = h.nsrc + (if r.isArray then 2 else 1)
  objs : h'.objs = h.objs
  run : h'.run = h.run
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  owned : own = false → h'.owned = h.owned
  inits : ∃ p, h'.inits = h.inits ++ (h.nsrc, .ver 0) :: (if r.isArray then [(h.nsrc + 1, .js (.prim p))] else [])

theorem createSP_made {own : Bool} {v : XJ P} {h : H P} (hp : Proxyable K h v) :
    ∃ h' r, createSP E K own v h = .ret (.ok (.prx h.prx.length) h') ∧ Made K own v h h' r := by
  have h4 : ¬ (callable K v = true ∨ Heap.proxyableProto (K.getProto h v) = false) := by
    rw [hp.call, hp.proto]; simp
  unfold createSP
  simp only [hp.obj, hp.mark, hp.exports, h4, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  cases ha : K.isArray h v
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, Bool.false_eq_true, ite_false]
    exact ⟨_, _, rfl, ⟨rfl, rfl, ha.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h], E.O.ofNat 0, rfl⟩⟩
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true]
    exact ⟨_, _, rfl, ⟨rfl, rfl, ha.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h], _, List.append_assoc _ _ _⟩⟩

theorem made (hT : E.T = K.toT) (hK : K.Ok) (own : Bool) {v : XJ P} {h : H P} (hp : Proxyable K h v) :
    ∃ h' r, proxifyO E own v h = .ret (.ok (.prx h.prx.length) h') ∧ Made K own v h h' r := by
  rw [proxifyO_steps hT hK]; exact createSP_made hp

/-- **CreateStateProxy returns its argument, and does nothing, exactly when the argument is not proxyable** (steps 1 to 5 of
  sec-createstateproxy, req state.proxy.non-proxyable). For a proxyable value its result is another object. -/
theorem kept_iff (hT : E.T = K.toT) (hK : K.Ok) (own : Bool) (v : XJ P) (h : H P) :
    proxifyO E own v h = .ret (.ok v h) ↔ ¬ Proxyable K h v := by
  refine ⟨fun h1 hp => ?_, fun hn => by rw [proxifyO_steps hT hK]; exact createSP_kept hn⟩
  obtain ⟨h', r, h2, _⟩ := made hT hK own hp
  rw [h1] at h2
  have hm := hp.mark
  cases h2
  cases hm

/-- The values that req state.proxy.non-proxyable lists: `undefined`, `null` and the other primitives; functions; every
  object whose prototype is neither %Object.prototype% nor %Array.prototype%, which are the instances of classes, `Date`, `Map`,
  `Set` and the DOM nodes, `Object.create(null)` and `Object.create(o)`, also when `o` is a state proxy or an object that the program
  created. -/
inductive Listed (K : Heap P) : XJ P → Prop
  | undef : Listed K .undef
  | prim (p : P) : Listed K (.prim p)
  | func {a : Nat} : K.call a = true → Listed K (.ext a)
  | nullProto {a : Nat} : (K a).pxy = none → (K a).proto = none → Listed K (.ext a)
  | proto {a : Nat} {t : XJ P} : (K a).pxy = none → (K a).proto = some t → t ≠ .ext 0 → t ≠ .ext 1 → Listed K (.ext a)

/-- **Primitives, functions and objects with another prototype are not proxied** (req state.proxy.non-proxyable). -/
theorem non_proxyable (hT : E.T = K.toT) (hK : K.Ok) {v : XJ P} (hv : Listed K v) : Kept E v := by
  intro own h
  rw [kept_iff hT hK]
  intro hp
  have key : ∀ a, (K a).pxy = none → isStateP K (.ext a) = false → K.getProto h (.ext a) = (K a).proto := by
    intro a h1 h2
    rw [(getProto_ext hK ((mark_beq a).1 h2) h).1]
    unfold Heap.proto; rw [Heap.strip_self h1]
  cases hv with
  | undef => exact absurd hp.obj (by simp [isObj])
  | prim p => exact absurd hp.obj (by simp [isObj])
  | func h1 => exact absurd hp.call (by simp [callable, h1])
  | nullProto h1 h2 => have := hp.proto; rw [key _ h1 hp.mark, h2] at this; cases this
  | @proto a t h1 h2 h3 h4 =>
    have := hp.proto
    rw [key _ h1 hp.mark, h2] at this
    match t, h3, h4 with
    | .ext 0, h3, _ => exact h3 rfl
    | .ext 1, _, h4 => exact h4 rfl
    | .ext (b + 2), _, _ => cases this
    | .undef, _, _ => cases this
    | .prim _, _, _ => cases this
    | .prx _, _, _ => cases this
    | .ho _, _, _ => cases this

/-- **The exports object of a component instance is not proxied** (req state.proxy.component-exports), although its prototype
  is %Object.prototype%. -/
theorem exports_kept (hT : E.T = K.toT) (hK : K.Ok) {a : Nat} (ha : (K a).comp = true) : Kept E (.ext a) := by
  intro own h
  rw [kept_iff hT hK]
  intro hp
  have := hp.exports
  simp [isExports, ha] at this

/-- **A state proxy is returned as it is** (req state.proxy.idempotent). -/
theorem proxy_kept (i : Nat) : Kept E (.prx i : XJ P) := fun _ _ => rfl

theorem marked_kept (hT : E.T = K.toT) (hK : K.Ok) {a : Nat} (ha : K.mark a ≠ .no) : Kept E (.ext a) := by
  intro own h
  rw [kept_iff hT hK]
  intro hp
  exact ha ((mark_beq a).1 hp.mark)

/-- **A user Proxy whose target is a state proxy and whose handler has no `has` trap is returned as it is** (req
  state.proxy.idempotent-wrapper), and reads and writes through it reach the state proxy. -/
theorem wrapper_kept (hT : E.T = K.toT) (hK : K.Ok) {a i : Nat} (ha : (K a).pxy = some (.prx i, none)) :
    Kept E (.ext a) ∧ proxyOf E (.ext a) = some i := by
  have hm := Heap.mark_prx ha
  refine ⟨marked_kept hT hK (by rw [hm]; simp), ?_⟩
  simp [proxyOf, hT, Heap.toT, Heap.kind, hm]

/-- The same for a user Proxy around such a user Proxy (sec-isstateproxy: every object whose [[HasProperty]] reaches a state
  proxy). -/
theorem wrapper_nested (hT : E.T = K.toT) (hK : K.Ok) {a b : Nat} (ha : (K a).pxy = some (.ext b, none)) (hb : K.mark b ≠ .no) :
    Kept E (.ext a) :=
  marked_kept hT hK (by rw [Heap.mark_ext (hK.layered.pxy a b _ ha) ha]; exact hb)

/-- **A user Proxy whose target is a proxyable object outside the runtime is proxied as usual** (req
  state.proxy.idempotent-wrapper): the new state proxy has the user Proxy as its target. `tr` is what a `has` trap answers for the
  marker, if there is one. -/
theorem wrapper_plain (hT : E.T = K.toT) (hK : K.Ok) {a b : Nat} {tr : Option Bool} (ha : (K a).pxy = some (.ext b, tr)) (htr : tr ≠ some true)
    (hc : (K a).comp = false) {h : H P} (hb : Proxyable K h (.ext b)) (own : Bool) :
    ∃ h' r, proxifyO E own (.ext a) h = .ret (.ok (.prx h.prx.length) h') ∧ Made K own (.ext a) h h' r := by
  have hlt := hK.layered.pxy a b _ ha
  have hs := Heap.strip_ext hlt ha
  have hm : K.mark a = .no := by
    cases tr with
    | none => rw [Heap.mark_ext hlt ha]; exact (mark_beq b).1 hb.mark
    | some x => rw [Heap.mark_trap ha]; cases x; rfl; exact absurd rfl htr
  refine made hT hK own ⟨rfl, (mark_beq a).2 hm, hc, ?_, ?_⟩
  · have := hb.call
    simp only [callable, Heap.call] at this ⊢
    rw [hs]; exact this
  · have := hb.proto
    simp only [Heap.getProto, Heap.base] at this ⊢
    rw [hs]; exact this

end SvelteReactivity.Pkg04State07
