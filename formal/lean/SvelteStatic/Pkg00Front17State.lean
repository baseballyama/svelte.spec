/-
  Annex D.5 (SvelteStatic), work package 00-front-17, part 1: the runtime errors that Clauses 3 to 7
  require (conformance.runtime.error, conformance.runtime.error-code).

  `RaisesA q c w r` says that the document requires, by the requirement `q`, a runtime error with the
  code `c`, that the condition of `q` holds, and that `r` is the code that is read off the result which
  the model of the operation computes. The hypotheses of a constructor are the condition of the
  requirement, in the terms of the model that owns it; the last index is a function of the result of the
  model, never the code itself. So `RaisesA.code`, that `r` is the code `c`, fails when a model stops to
  throw, or throws another error.
-/
import SvelteStatic.Pkg00Front09Host
import SvelteStdlib
import SvelteRender
import SvelteReactivity.Pkg04State05Vars
import SvelteReactivity.Pkg04State06Unsafe
import SvelteReactivity.Pkg04State07Tracked
import SvelteReactivity.Pkg04State08Reqs
import SvelteReactivity.Pkg04State10Fields
import SvelteReactivity.Pkg04State13World
import SvelteReactivity.Pkg05DerivedEffects02Writes
import SvelteReactivity.Pkg05DerivedEffects03Reqs
import SvelteReactivity.Pkg05DerivedEffects04Reqs
import SvelteReactivity.Pkg05DerivedEffects06Depth
import SvelteReactivity.Pkg05DerivedEffects07Reqs
import SvelteReactivity.Pkg06Props04Reqs
import SvelteReactivity.Pkg06Props08Unsafe
import SvelteReactivity.Pkg06Props09Reqs
import SvelteReactivity.Pkg07Reactivity04Term
import SvelteReactivity.Pkg07Reactivity09Check
import SvelteReactivity.Pkg06Props07Reqs

set_option autoImplicit true

namespace SvelteStatic.Pkg00Front17

open SvelteReactivity SvelteStdlib

/-- How an error reaches the program: it is thrown by the operation, or it is reported (to an error
    boundary, or as an unhandled error) because no caller is on the stack (conformance.runtime.error). -/
inductive Way where
  | thrown
  | reported
deriving Repr, DecidableEq

/-! ## Reading the code from the results of the models -/

/-- The code in a result of the scoping model of stores. -/
def ofStore : Pkg03Scoping05.Res → Option String
  | .err (.code c) => some c
  | _ => none

/-- The code of an error of the state model. -/
def ofSt : StateExt.Err → Option String
  | .rt c => some c
  | _ => none

/-- The code of the error in a result of the state model. -/
def ofRes {P α : Type} : StateExt.Res P α → Option String
  | .err e _ => ofSt e
  | _ => none

def ofGot {V : Type} : Pkg04State13.Got V → Option String
  | .runtimeError c => some c
  | _ => none

/-- The code of the exception value of an outcome: the heap holds the error object. -/
def ofOut {P : Type} (o : Pkg05DerivedEffects02.Out P) : Option String :=
  match o.res with
  | .error (.obj a) => match o.st.heap[a]? with
    | some (.err c) => some c
    | _ => none
  | _ => none

/-- The codes of the errors of the model of effect creation. -/
def ofEff {V : Type} : Pkg05DerivedEffects04.Err V → Option String
  | .orphan => some "effect_orphan"
  | .unowned => some "effect_in_unowned_derived"
  | .inTeardown => some "effect_in_teardown"
  | .unsafeMutation => some "state_unsafe_mutation"
  | .selfRef => some "derived_references_self"
  | _ => none

/-- The codes of the errors of the model of CheckMutation. -/
def ofMut {V : Type} : Pkg07Reactivity09.Err V → Option String
  | .unsafeMutation => some "state_unsafe_mutation"
  | .selfRef => some "derived_references_self"
  | .noEffectHere => some "effect_orphan"
  | _ => none

/-- The code of an exception, or none for a normal completion. -/
def ofExcept {ε α : Type} (f : ε → Option String) : Except ε α → Option String
  | .error e => f e
  | .ok _ => none

/-- The codes of the errors of the batch model. -/
def ofBatch {X : Type} : Pkg07Reactivity04.Err X → Option String
  | .depth => some "effect_update_depth_exceeded"
  | .user _ => none

/-- What the caller of `flushSync` or `tick`, or the host for a microtask, observes. -/
def ofObs {V X : Type} : Pkg07Reactivity04.Obs V X → Option String
  | .throws x | .rejects x | .uncaught x => ofBatch x
  | _ => none

/-- The error passed to the error boundary `b` by an event of a flush. -/
def ofPass {X : Type} (b : Nat) : Pkg07Reactivity04.BE X → Option String
  | .pass b' x => if b' = b then ofBatch x else none
  | _ => none

def ofFlush {V : Type} : Pkg05DerivedEffects06.Outcome V → Option String
  | .depthExceeded _ => some "effect_update_depth_exceeded"
  | _ => none

/-- `$effect.pending()` logs the effect whose boundary it asks; without one it throws. -/
def ofPend : Pkg05DerivedEffects07.Ev → Option String
  | .pend none => some "effect_pending_outside_reaction"
  | _ => none

/-! ## The errors -/

inductive RaisesA : String → String → Way → Option String → Prop
  /-- store.sub.invalid-shape -/
  | storeShape {cfg : Pkg03Scoping05.Cfg} {st : Pkg03Scoping05.St} {md i n v}
      (hd : cfg.dev = true) (h1 : v ≠ .undef) (h2 : v ≠ .null)
      (h3 : ∀ o, v = .obj o → cfg.callable o = false) :
      RaisesA "store.sub.invalid-shape" "store_invalid_shape" .thrown
        (ofStore (Pkg03Scoping05.storeGet cfg md i n v st).1)
  /-- state.rune.outside-svelte -/
  | runeOutside {V : Type} {w : Pkg04State13.World V} {x : String} {l : List (Pkg04State13.Step V)}
      (hx : x ∈ ["$state", "$derived", "$effect", "$inspect", "$props", "$bindable"])
      (h0 : List.lookup x w = none) (hl : .load true ∈ l)
      (ha : (∀ v, ¬ .assign x v ∈ l) ∨ Pkg04State13.lastAssigned x l = some none) :
      RaisesA "state.rune.outside-svelte" "rune_outside_svelte" .thrown
        (ofGot ((Pkg04State13.World.after w l).read x))
  /-- state.decl.logical-assignment: the assignment short-circuits, in a derived. -/
  | logicShort {P : Type} [DecidableEq P] {E : StateExt.Env P} {C : Pkg04State05.Prog P} {n : Nat}
      {eq : Nat → StateExt.SV P → StateExt.SV P → Bool} {x op} (r : Pkg04State05.Ex P)
      {sl : Pkg04State05.Slots} {s : Nat} {h : StateExt.H P} {σ : Nat → StateExt.SV P}
      (hs : sl.at x = some s) (ht : Pkg04State05.LOp.takes C.js op (Pkg04State05.val h σ s) = false) :
      RaisesA "state.decl.logical-assignment" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State05.eval E C n (.derived (.logic x op r)) sl h)).1.1)
  /-- state.unsafe-mutation.derived: a variable, in the run of a derived. -/
  | var {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (s : Nat) (raw : Bool)
      (v : StateExt.XJ P) (eq σ) (hk : h.rx = some .derived) (hu : h.untrack = false)
      (ho : ¬ s ∈ h.owned) :
      RaisesA "state.unsafe-mutation.derived" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (StateExt.setVar E s raw v h)).1)
  /-- state.unsafe-mutation.derived: a state field of a class instance, in the run of a derived. -/
  | field {P : Type} [DecidableEq P] {E : StateExt.Env P} {C : Pkg04State10.Prog P} {eq} {n : Nat}
      {fr : Pkg04State10.Frame P} {o e : Pkg04State10.Ex P} {h h1 h2 : StateExt.H P} {σ σ1 σ2}
      {a d s : Nat} {r : Pkg04State10.Acc} {w : StateExt.XJ P} {A1 A2}
      (hE : Pkg04State10.EnvObj E) (hC : C.NoHide) (hg : Pkg04State10.Good C h σ)
      (hs : Pkg04State10.slotOf h a d = some s)
      (ho : Pkg04State10.Runs E C eq n fr o (StateExt.startRun .derived h) σ (.ext a) h1 A1 σ1)
      (hf : Pkg04State10.FieldAt C h1 a r d) (he : Pkg04State10.Runs E C eq n fr e h1 σ1 w h2 A2 σ2) :
      RaisesA "state.unsafe-mutation.derived" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State10.eval E C n fr (.derived (.set o r e)) h)).1)
  /-- state.unsafe-mutation.proxy: an assignment. -/
  | proxySet {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (i : Nat)
      (r : StateExt.PR P) (k : StateExt.PKey) (v : StateExt.XJ P) (eq σ)
      (hi : StateExt.prxAt h i = some r) (hk : h.rx = some .derived) (hu : h.untrack = false)
      (ho : ¬ r.version ∈ h.owned) :
      RaisesA "state.unsafe-mutation.proxy" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (StateExt.proxySet E i k v h)).1)
  /-- state.unsafe-mutation.proxy: a deletion. -/
  | proxyDelete {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (i : Nat)
      (r : StateExt.PR P) (k : StateExt.PKey) (eq σ)
      (hi : StateExt.prxAt h i = some r) (hk : h.rx = some .derived) (hu : h.untrack = false)
      (ho : ¬ r.version ∈ h.owned) :
      RaisesA "state.unsafe-mutation.proxy" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (StateExt.pdelete E i k h)).1)
  /-- derived.unsafe-mutation: `Object.defineProperty` on a state proxy, in the run of a derived. -/
  | proxyDefine {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (i : Nat)
      (r : StateExt.PR P) (k : StateExt.PKey) (d : StateExt.DIn P) (v : StateExt.XJ P) (eq σ)
      (hi : StateExt.prxAt h i = some r) (hd : d.value = some v)
      (hf : ¬ (d.accessor ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false))
      (hk : h.rx = some .derived) (hu : h.untrack = false) (ho : ¬ r.version ∈ h.owned) :
      RaisesA "derived.unsafe-mutation" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (StateExt.pdefine E i k d h)).1)
  /-- state.unsafe-mutation.template: the test of a block, or an expression tag that calls a function. -/
  | template {P : Type} [DecidableEq P] {E : StateExt.Env P} {J : Pkg04State06.JS P} {loaded : Bool} {eq}
      {c : Option Pkg04State06.Mode} {p : Pkg04State06.Place} {h h' : StateExt.H P} {σ σ'} {n n' : Nat}
      {t w : Pkg04State06.Tm P} {ρ ρ' : Pkg04State06.Rho P}
      (hE : Pkg04State06.EnvOwn E) (hr : Pkg04State06.runesFlag loaded c = true) (hp : p ≠ .plainTag)
      (hv : Pkg04State06.Versions h)
      (hw : Pkg04State06.Reaches E J loaded eq n' w ρ' h' σ' n t ρ
        (Pkg04State06.beginRun (Pkg04State06.kindIn (Pkg04State06.runesFlag loaded c) p.kind) h) σ)
      (hf : Pkg04State06.Foreign E J loaded eq ρ' h' σ' n' w) :
      RaisesA "state.unsafe-mutation.template" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State06.evalT E J loaded n t ρ
          (Pkg04State06.beginRun (Pkg04State06.kindIn (Pkg04State06.runesFlag loaded c) p.kind) h))).1)
  /-- reactivity.set.effects-may-write: the expression tag that the template memoizes in a derived. -/
  | memo {P : Type} [DecidableEq P] {E : StateExt.Env P} {J : Pkg04State06.JS P} {loaded : Bool} {eq}
      {c : Option Pkg04State06.Mode} {p : Pkg04State06.Place} {h h' : StateExt.H P} {σ σ'} {n n' : Nat}
      {t w : Pkg04State06.Tm P} {ρ ρ' : Pkg04State06.Rho P}
      (hE : Pkg04State06.EnvOwn E) (hr : Pkg04State06.runesFlag loaded c = true) (hp : p = .callTag)
      (hv : Pkg04State06.Versions h)
      (hw : Pkg04State06.Reaches E J loaded eq n' w ρ' h' σ' n t ρ
        (Pkg04State06.beginRun (Pkg04State06.kindIn (Pkg04State06.runesFlag loaded c) p.kind) h) σ)
      (hf : Pkg04State06.Foreign E J loaded eq ρ' h' σ' n' w) :
      RaisesA "reactivity.set.effects-may-write" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State06.evalT E J loaded n t ρ
          (Pkg04State06.beginRun (Pkg04State06.kindIn (Pkg04State06.runesFlag loaded c) p.kind) h))).1)
  /-- state.unsafe-mutation.eager: also inside `untrack`. -/
  | eager {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (s : Nat) (raw : Bool)
      (v : StateExt.XJ P) (eq σ) (hk : h.rx = some .eager) (ho : ¬ s ∈ h.owned) (m)
      (hm : m = StateExt.setVar E s raw v ∨ m = StateExt.untrack (StateExt.setVar E s raw v)) :
      RaisesA "state.unsafe-mutation.eager" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (m h)).1)
  /-- state.unsafe-mutation.eager: a property of a state proxy, also inside `untrack`. -/
  | eagerProxy {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (i : Nat)
      (r : StateExt.PR P) (k : StateExt.PKey) (eq σ) (hi : StateExt.prxAt h i = some r)
      (hk : h.rx = some .eager) (ho : ¬ r.version ∈ h.owned) (op : StateExt.M P Unit)
      (hop : (∃ v, op = StateExt.proxySet E i k v) ∨ op = StateExt.pdelete E i k ∨
        ∃ d v, d.value = some v ∧ ¬ (d.accessor ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false) ∧
          op = StateExt.pdefine E i k d) (m) (hm : m = op ∨ m = StateExt.untrack op) :
      RaisesA "state.unsafe-mutation.eager" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (m h)).1)
  /-- state.unsafe-mutation.mode: whatever else is loaded. -/
  | mode {P : Type} [DecidableEq P] {E : StateExt.Env P} {J : Pkg04State06.JS P} {eq} (loaded : Bool)
      {h0 h' : StateExt.H P} {σ σ'} {n n' : Nat} {t w : Pkg04State06.Tm P} {ρ ρ' : Pkg04State06.Rho P}
      (hE : Pkg04State06.EnvOwn E) (hv : Pkg04State06.Versions h0)
      (hw : Pkg04State06.Reaches E J loaded eq n' w ρ' h' σ' n t ρ (Pkg04State06.beginRun .derived h0) σ)
      (hf : Pkg04State06.Foreign E J loaded eq ρ' h' σ' n' w) :
      RaisesA "state.unsafe-mutation.mode" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ
          (Pkg04State06.evalT E J loaded (n + 1) (.derived (some .runes) t) ρ h0)).1)
  /-- state.proxy.define-fixed: `Object.defineProperty`. -/
  | define {P : Type} [DecidableEq P] {E : StateExt.Env P} {h : StateExt.H P} {i : Nat}
      {r : StateExt.PR P} (k : StateExt.PKey) {d : StateExt.DIn P} (eq σ)
      (hi : StateExt.prxAt h i = some r)
      (hd : d.accessor = true ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false) :
      RaisesA "state.proxy.define-fixed" "state_descriptors_fixed" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State08.defineY E i k d h)).1)
  /-- Step 1 of sec-stateproxydefineownproperty: `Object.defineProperty` with a descriptor without a value. -/
  | defineNoValue {P : Type} [DecidableEq P] {E : StateExt.Env P} {h : StateExt.H P} {i : Nat}
      {r : StateExt.PR P} (k : StateExt.PKey) {d : StateExt.DIn P} (eq σ)
      (hi : StateExt.prxAt h i = some r) (hd : d.value = none) :
      RaisesA "sec-stateproxydefineownproperty" "state_descriptors_fixed" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State08.defineY E i k d h)).1)
  /-- state.proxy.define-fixed: `Object.freeze`, when the own properties of the proxy and of its target
      agree (otherwise the invariant of [[OwnPropertyKeys]] gives a TypeError first). -/
  | freeze {P : Type} [DecidableEq P] {E : StateExt.Env P} {eq} {h : StateExt.H P} {σ} {i : Nat}
      {r : StateExt.PR P} {k : StateExt.PKey} {ks : List StateExt.PKey}
      (hT : StateExt.TLaws E.T) (hI : E.inv = Pkg04State08.ecma E.O) (hok : Pkg04State08.Ok E h σ)
      (hi : StateExt.prxAt h i = some r) (hu : Pkg04State08.Uniq r)
      (hk : Pkg04State08.keysNow E h σ r = k :: ks)
      (ha : StateExt.PInv.keys E.inv false (StateExt.tDescs E h.objs r.target) (k :: ks) = true)
      (hc : ∀ d, StateExt.tGop E h.objs r.target k = some d → Pkg04State08.conf d = true) :
      RaisesA "state.proxy.define-fixed" "state_descriptors_fixed" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State08.freezeY E i h)).1)
  /-- state.proxy.prototype-fixed -/
  | prototype {P : Type} [DecidableEq P] {K : Pkg04State07.Heap P} (J : Pkg04State07.Js P) (reflect : Bool)
      {o : StateExt.XJ P} {i : Nat} {v : StateExt.XJ P} (h : StateExt.H P) (eq σ)
      (ho : K.base o = .prx i) (hv : Pkg04State07.isObj v = true ∨ J.isNullV v = true) :
      RaisesA "state.proxy.prototype-fixed" "state_prototype_fixed" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg04State07.setProtoOf K J reflect o v h)).1)
  /-- derived.self-reference, reactivity.derived.self-reference: `code` reads the error object that the
      runtime makes for `derived_references_self`. -/
  | selfReference {V X : Type} (q) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) {stk chk : List Nat}
      {d : Nat} {st : Pkg05DerivedEffects03.St V X} (code : X → Option String)
      (hc : code c.referencesSelf = some "derived_references_self")
      (hq : q = "derived.self-reference" ∨ q = "reactivity.derived.self-reference")
      (hd : c.dev = true) (hs : d ∈ stk) (hn : d < st.nd) (hv : (st.ders d).val = none) :
      RaisesA q "derived_references_self" .thrown
        (ofExcept code (Pkg05DerivedEffects03.getM c (Pkg05DerivedEffects03.updD c (n + 1) stk chk) (.der d) st).2.1)
  /-- The same in a later evaluation: the derived has a value, a dependency has changed, and the owner is neither
      destroyed nor paused. -/
  | selfAgain {V X : Type} (q) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) {stk chk : List Nat}
      {d : Nat} {st st' : Pkg05DerivedEffects03.St V X} (code : X → Option String)
      (hc : code c.referencesSelf = some "derived_references_self")
      (hq : q = "derived.self-reference" ∨ q = "reactivity.derived.self-reference")
      (hd : c.dev = true) (hs : d ∈ stk) (hn : d < st.nd) (hv : (st.ders d).val ≠ none)
      (h : d ∈ chk ∨ Pkg05DerivedEffects03.Changed (Pkg05DerivedEffects03.updD c n stk (d :: chk)) (st.ders d).deps st st' ∧
        st'.stopped (st'.ders d).owner = false) :
      RaisesA q "derived_references_self" .thrown
        (ofExcept code (Pkg05DerivedEffects03.getM c (Pkg05DerivedEffects03.updD c (n + 1) stk chk) (.der d) st).2.1)
  /-- Step 3.c of sec-teardownvalue: a derived reads itself while a teardown function brings it up to date. -/
  | selfTeardown {V X : Type} (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) {stk chk : List Nat}
      {d : Nat} {st : Pkg05DerivedEffects03.St V X} (code : X → Option String)
      (hc : code c.referencesSelf = some "derived_references_self")
      (hd : c.dev = true) (hs : d ∈ stk) (hn : d < st.nd) (hv : st.cache d = none)
      (h : d ∈ chk ∨ (st.ders d).val = none ∨
        ∃ st', Pkg05DerivedEffects03.checkT (Pkg05DerivedEffects03.updT c n stk (d :: chk)) (st.ders d).deps st = (st', .dirty)) :
      RaisesA "sec-teardownvalue" "derived_references_self" .thrown
        (ofExcept code (Pkg05DerivedEffects03.getT c (Pkg05DerivedEffects03.updT c (n + 1) stk chk) (.der d) st).2.1)
  /-- derived.unsafe-mutation: a write to a variable, to a proxy or to a derived made before the run. -/
  | derivedWrite {P : Type} [DecidableEq P] {N : Pkg05DerivedEffects02.Ora P}
      (up : Nat → Pkg05DerivedEffects02.St P → Pkg05DerivedEffects02.St P) {k n : Nat}
      {st : Pkg05DerivedEffects02.St P} {r : Pkg05DerivedEffects02.Run P}
      (hp : Pkg05DerivedEffects02.Pre N (.derived k) n st r) (a : Pkg05DerivedEffects02.Act P)
      (hw : Pkg05DerivedEffects02.WritesOld n st a) :
      RaisesA "derived.unsafe-mutation" "state_unsafe_mutation" .thrown
        (ofOut (Pkg05DerivedEffects02.step N up (.derived k) a st r))
  /-- derived.unsafe-mutation: whoever reads the derived; the write is the last thing that its function
      does, after code that completes normally. -/
  | derivedCall {P : Type} [DecidableEq P] (g : Pkg05DerivedEffects02.Graph P) (d : Nat)
      (c : Pkg05DerivedEffects02.Code P) (a : Values.JV P → Pkg05DerivedEffects02.Act P)
      {st : Pkg05DerivedEffects02.St P} (hi : Pkg05DerivedEffects02.Inv g.N st) (v : Values.JV P)
      (hv : (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upBelow g d) (.derived d) c st {}).res = .ok v)
      (hw : Pkg05DerivedEffects02.WritesOld st.nsrc
        (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upBelow g d) (.derived d) c st {}).st (a v)) :
      RaisesA "derived.unsafe-mutation" "state_unsafe_mutation" .thrown
        (ofOut (Pkg05DerivedEffects02.call g.N (Pkg05DerivedEffects02.upBelow g d) d
          (.expr (c.andThen fun v => .act (a v) .done)) st))
  /-- effect.orphan -/
  | orphan {V : Type} {cf : Pkg05DerivedEffects04.Cfg V} {kind : Pkg05DerivedEffects04.EKind}
      (hk : kind ≠ .root) (td : Bool) (n : Nat) (fn : Pkg05DerivedEffects04.Prog V)
      (st : Pkg05DerivedEffects04.St V) :
      RaisesA "effect.orphan" "effect_orphan" .thrown
        (ofExcept ofEff (Pkg05DerivedEffects04.go cf (n + 1) (.mk { ae := none, ar := none, td := td } kind fn) st).2)
  /-- effect.unowned-derived -/
  | unowned {V : Type} {cf : Pkg05DerivedEffects04.Cfg V} {kind : Pkg05DerivedEffects04.EKind}
      (hk : kind ≠ .root) (c : Pkg05DerivedEffects04.Ctx) (d n : Nat) (fn : Pkg05DerivedEffects04.Prog V)
      (st : Pkg05DerivedEffects04.St V) :
      RaisesA "effect.unowned-derived" "effect_in_unowned_derived" .thrown
        (ofExcept ofEff (Pkg05DerivedEffects04.go cf (n + 1) (.mk (Pkg05DerivedEffects04.ctxD c none d) kind fn) st).2)
  /-- effect.in-teardown -/
  | inTeardown {V : Type} {cf : Pkg05DerivedEffects04.Cfg V} {kind : Pkg05DerivedEffects04.EKind}
      (hk : kind ≠ .root) (a : Nat) (ar : Option Pkg05DerivedEffects04.Rx) (n : Nat) (fn : Pkg05DerivedEffects04.Prog V)
      (st : Pkg05DerivedEffects04.St V) :
      RaisesA "effect.in-teardown" "effect_in_teardown" .thrown
        (ofExcept ofEff (Pkg05DerivedEffects04.go cf (n + 1) (.mk { ae := some a, ar := ar, td := true } kind fn) st).2)
  /-- effect.update-depth: the rounds of the flush never settle, and no boundary handles the error. -/
  | updateDepth {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V) (Q : St V → List Nat) (k n : Nat)
      {st : St V} (hb : Pkg05DerivedEffects06.Busy g Q n (Pkg05DerivedEffects06.flushStart st))
      (hs : ¬ Pkg05DerivedEffects06.settled (Pkg05DerivedEffects06.rounds g Q n (Pkg05DerivedEffects06.flushStart st))) {e : Nat}
      (he : (Pkg05DerivedEffects06.rounds g Q n (Pkg05DerivedEffects06.flushStart st)).sched.getLast? = some e)
      (hd : (Pkg05DerivedEffects06.rounds g Q n (Pkg05DerivedEffects06.flushStart st)).dead e = false)
      (hh : ∀ b, ¬ Pkg05DerivedEffects06.Handler g (Pkg05DerivedEffects06.rounds g Q n (Pkg05DerivedEffects06.flushStart st)) e b) :
      RaisesA "effect.update-depth" "effect_update_depth_exceeded" .thrown
        (ofFlush (Pkg05DerivedEffects06.flush g Q n (k + 1) st))
  /-- effect.pending.outside: in any program, for each call of `$effect.pending()`. -/
  | pending {n : Nat} {st : Pkg05DerivedEffects07.St} (hr : Pkg05DerivedEffects07.Reach n st)
      {l1 l2 l3 : List Pkg05DerivedEffects07.Ev} {f c r}
      (hl : st.log = l1 ++ .enter f c :: l2 ++ .pend r :: l3) (hc : Pkg05DerivedEffects07.Closed l2)
      (he : Pkg05DerivedEffects07.effectOf l1 f = none) (ha : Pkg05DerivedEffects07.reactionOf l1 f = none) :
      RaisesA "effect.pending.outside" "effect_pending_outside_reaction" .thrown (ofPend (.pend r))
  /-- props.rest.readonly -/
  | restReadonly {P : Type} [DecidableEq P] (Q : StateExt.PropsObj P) (reserved : List String)
      (t : Pkg06Props07.Target) (k : StateExt.PKey) (v : StateExt.XJ P) (h : StateExt.H P) (eq σ) :
      RaisesA "props.rest.readonly" "props_rest_readonly" .thrown
        (ofRes (StateExt.Prg.exec eq σ (Pkg06Props07.write (Pkg06Props07.restOf Q reserved t true) k (.assign v) h)).1)
  /-- bindable.bind-undefined -/
  | bindUndefined {P : Type} [DecidableEq P] {g : Pkg05DerivedEffects02.Graph P} {u : P}
      {R : Pkg06Props04.Ref P} {st s : Pkg05DerivedEffects02.St P} {r rs : Pkg05DerivedEffects02.Run P}
      {m : Pkg05DerivedEffects02.Mode} (written : Bool) {x}
      (hb : Pkg06Props04.Begins g m u R st r true s rs)
      (hv : (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upd g) m (R.get u) s rs).res = .ok .undef)
      (hf : R.fallback.isSome = true)
      (hx : (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upd g) m (Pkg06Props04.fallbackRead R)
        (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upd g) m (R.get u) s rs).st
        (Pkg05DerivedEffects02.exec g.N (Pkg05DerivedEffects02.upd g) m (R.get u) s rs).run).res = .ok x) :
      RaisesA "bindable.bind-undefined" "props_invalid_value" .thrown
        (ofOut (Pkg06Props04.initProp g.N (Pkg05DerivedEffects02.upd g) m u R written st r).out)
  /-- inspect.unsafe-mutation: an assignment in the callback of `$inspect(...).with`, also in `untrack`. -/
  | inspectUnsafe {P : Type} [DecidableEq P] (C : Pkg06Props08.Ctx P) (hC : StateExt.EnvKeeps C.E) (i : Nat)
      (I : StateExt.Inspect P) (hI : StateExt.Keeps I.thunk) (b : Bool) (w : Pkg06Props08.W P)
      (p : Pkg06Props08.Path P) (hp : Pkg06Props08.Completes C I (w.enter .eager) w.σ p)
      {op : StateExt.M P Unit} (ho : Pkg06Props08.Assigns C.E w.h op) {h1 σ1}
      (hr : Pkg06Props08.Performs (Pkg06Props08.eqs C.E) op h1 σ1
        (StateExt.untrack (C.E.fns p.f .undef (Pkg06Props08.typeOf I b :: p.cs))) p.h3 p.σ3) :
      RaisesA "inspect.unsafe-mutation" "state_unsafe_mutation" .thrown
        ((Pkg06Props08.inspRun C i I b (w.enter .eager) w.σ).exc.bind ofSt)
  /-- inspect.unsafe-mutation: an assignment in the inspected expressions. The exception ends them, and the run
      (inspect.exception). -/
  | inspectThunk {P : Type} [DecidableEq P] (C : Pkg06Props08.Ctx P) (I : StateExt.Inspect P)
      (w : Pkg06Props08.W P) {op : StateExt.M P Unit} (ho : Pkg06Props08.Assigns C.E w.h op) {h1 σ1}
      (hr : Pkg06Props08.Performs (Pkg06Props08.eqs C.E) op h1 σ1 I.thunk (w.enter .eager) w.σ) :
      RaisesA "inspect.unsafe-mutation" "state_unsafe_mutation" .thrown
        (ofRes ((I.thunk (w.enter .eager)).exec (Pkg06Props08.eqs C.E) w.σ).1)
  /-- inspect.unsafe-mutation: an assignment in the expression that gives the callback. -/
  | inspectExpression {P : Type} [DecidableEq P] (C : Pkg06Props08.Ctx P) (hC : StateExt.EnvKeeps C.E) (i : Nat)
      (I : StateExt.Inspect P) (ht : I.withType = true) (hI : StateExt.Keeps I.thunk) (b : Bool) (w : Pkg06Props08.W P)
      {vals cs : List (StateExt.XJ P)} {h1 h2 : StateExt.H P}
      (e1 : ((I.thunk (w.enter .eager)).exec (Pkg06Props08.eqs C.E) w.σ).1 = .ok vals h1)
      (e2 : ((Pkg06Props08.snapC C vals h1).exec (Pkg06Props08.eqs C.E)
        ((I.thunk (w.enter .eager)).exec (Pkg06Props08.eqs C.E) w.σ).2.2).1 = .ok cs h2)
      {op : StateExt.M P Unit} (ho : Pkg06Props08.Assigns C.E w.h op) {h3 σ3}
      (hr : Pkg06Props08.Performs (Pkg06Props08.eqs C.E) op h3 σ3 (StateExt.untrack (C.E.fns I.inspector .undef [])) h2
        ((Pkg06Props08.snapC C vals h1).exec (Pkg06Props08.eqs C.E)
          ((I.thunk (w.enter .eager)).exec (Pkg06Props08.eqs C.E) w.σ).2.2).2.2) :
      RaisesA "inspect.unsafe-mutation" "state_unsafe_mutation" .thrown
        ((Pkg06Props08.inspRun C i I b (w.enter .eager) w.σ).exc.bind ofSt)
  /-- Step 1 of sec-evaluateinspect: `$inspect` in a derived whose owner is null. -/
  | inspectUnowned {P : Type} [DecidableEq P] (E : Pkg06Props09.U P) (hl : E.mode.live = true)
      (c : Pkg06Props09.Cur) (I : StateExt.Inspect P) (s : Pkg06Props09.S P) (ha : c.ae = none)
      (hr : s.w.h.rx ≠ none) :
      RaisesA "sec-evaluateinspect" "effect_in_unowned_derived" .thrown (ofExcept ofSt (Pkg06Props09.evalI E c I s).1)
  /-- Step 1 of sec-evaluateinspect: `$inspect` while a teardown function is called. -/
  | inspectTeardown {P : Type} [DecidableEq P] (E : Pkg06Props09.U P) (hl : E.mode.live = true)
      (c : Pkg06Props09.Cur) (I : StateExt.Inspect P) (s : Pkg06Props09.S P) (ha : c.ae ≠ none) (ht : c.td = true) :
      RaisesA "sec-evaluateinspect" "effect_in_teardown" .thrown (ofExcept ofSt (Pkg06Props09.evalI E c I s).1)
  /-- inspect.orphan: in development mode, on the client. -/
  | inspectOrphan {P : Type} [DecidableEq P] (E : Pkg06Props09.U P) (hl : E.mode.live = true)
      (c : Pkg06Props09.Cur) (I : StateExt.Inspect P) (s : Pkg06Props09.S P) (ha : c.ae = none)
      (hr : s.w.h.rx = none) :
      RaisesA "inspect.orphan" "effect_orphan" .thrown (ofExcept ofSt (Pkg06Props09.evalI E c I s).1)
  /-- reactivity.set.unsafe-mutation.derived -/
  | setDerived {P : Type} [DecidableEq P] (E : StateExt.Env P) (h : StateExt.H P) (s : Nat) (raw : Bool)
      (v : StateExt.XJ P) (eq σ) (ho : ¬ s ∈ h.owned) (hk : h.rx = some .derived) (hu : h.untrack = false) :
      RaisesA "reactivity.set.unsafe-mutation.derived" "state_unsafe_mutation" .thrown
        (ofRes (StateExt.Prg.exec eq σ (StateExt.setVar E s raw v h)).1)
  /-- reactivity.set.unsafe-mutation.block, reactivity.set.unsafe-mutation.eager: a write that the run of
      a block effect reaches, or that the run of an eager effect reaches, there also in `untrack`. -/
  | setRun {V : Type} {cf : Pkg07Reactivity09.Cfg V} {n m : Nat} {fl : Bool} {e : Nat} {u : Bool} {i : Nat}
      {v : V} {st st' : Pkg07Reactivity09.St V} (q)
      (hq : q = "reactivity.set.unsafe-mutation.block" ∧ (st.effs e).kind = .block ∧ u = false ∨
        q = "reactivity.set.unsafe-mutation.eager" ∧ (st.effs e).kind = .eager)
      (hi : Pkg07Reactivity09.Inv st) (hd : (st.effs e).dead = false)
      (hf : fl = true ∨ Pkg07Reactivity09.fresh (st.effs e) = true)
      {k : Except (Pkg07Reactivity09.Err V) V → Pkg07Reactivity09.Prog V}
      (ha : Pkg07Reactivity09.Arrives cf n (st.effs e).fn (Pkg07Reactivity09.beginE e st) (m + 2)
        (.write u i v k) st')
      (ho : ¬ .own st.nr (.src i) ∈ st'.log) (hk : ∀ x, k (.error x) = .throw x) :
      RaisesA q "state_unsafe_mutation" .thrown
        (ofExcept ofMut (Pkg07Reactivity09.go cf (n + 1) (.runE fl e) st).2)
  /-- batch.depth-exceeded, reactivity.inv.termination, effect.update-depth: the operation that performed the flush
      throws, also after error boundaries handled the error below the hard limit. -/
  | depth {V X R : Type} [Inhabited V] [DecidableEq V] {g : Pkg07Reactivity04.BG V X R} (q)
      (hq : q = "batch.depth-exceeded" ∨ q = "reactivity.inv.termination" ∨ q = "effect.update-depth")
      (hg : g.x.Acyclic) {st s : Pkg07Reactivity04.BS V X R} (hi : Pkg07Reactivity04.Idle g st)
      (ht : st.tasks = []) (hr : Pkg07Reactivity04.Returns g .flush (Pkg07Reactivity04.startBatch st))
      (hu : Pkg07Reactivity04.Unsettled g (Pkg07Reactivity04.startBatch st)) (w : Pkg07Reactivity04.How)
      {o} (fuel : Nat) (hs : Pkg07Reactivity04.runOp g fuel (.flush w) st = some (s, o)) :
      RaisesA q "effect_update_depth_exceeded" (if w = .micro then .reported else .thrown) (ofObs o)
  /-- batch.depth-exceeded-boundary, effect.update-depth: below the hard limit, the nearest boundary of the effect scheduled
      last gets the error. -/
  | depthBoundary {V X R : Type} [Inhabited V] [DecidableEq V] {g : Pkg07Reactivity04.BG V X R} (q)
      (hq : q = "batch.depth-exceeded-boundary" ∨ q = "effect.update-depth")
      (hg : g.x.Acyclic) {st s : Pkg07Reactivity04.BS V X R} (hi : Pkg07Reactivity04.Bs g st)
      (hs : st.m.sched ≠ []) (hl : g.limit < st.m.count) (hh : ¬ g.hard < st.m.count) {b : Nat}
      (hd : st.m.dead (st.m.sched.getLast hs) = false)
      (hb : Pkg07Reactivity04.Nearest g st (some (st.m.sched.getLast hs)) b)
      (hr : Pkg07Reactivity04.ranB st.m b = true) (fuel : Nat) (hf : Pkg07Reactivity04.goB g fuel .flush st = some s) :
      RaisesA q "effect_update_depth_exceeded" .reported
        (s.log[st.log.length + 2]?.bind (ofPass b))

/-- conformance.runtime.error, conformance.runtime.error-code, Clauses 3 to 7: where the document requires
    a runtime error, the operation throws or reports an error, and its code is the specified one. -/
theorem RaisesA.code {q c : String} {w : Way} {r : Option String} (h : RaisesA q c w r) : r = some c := by
  cases h
  case storeShape hd h1 h2 h3 => rw [Pkg03Scoping05.invalid_shape.2 ⟨hd, h1, h2, h3⟩]; rfl
  case runeOutside hx h0 hl ha => rw [(Pkg04State13.rune_outside_iff hx h0 hl).2 ha]; rfl
  case logicShort r _ _ _ _ hs ht =>
    obtain ⟨h', A', he, _⟩ := Pkg04State05.logic_short_derived r hs ht
    rw [he]; rfl
  case var E h s raw v eq σ hk hu ho =>
    rw [StateExt.unsafe_var E h s raw v ⟨_, hk, .inl rfl, .inl hu⟩ ho]; rfl
  case field hE hC hg hs ho hf he =>
    obtain ⟨h', e⟩ := Pkg04State10.assign_derived_throws hE hC hg hs ho hf he
    rw [e]; rfl
  case proxySet E h i r k v eq σ hi hk hu ho =>
    rw [StateExt.unsafe_set E h i r k v hi ⟨_, hk, .inl rfl, .inl hu⟩ ho]; rfl
  case proxyDelete E h i r k eq σ hi hk hu ho =>
    rw [StateExt.unsafe_delete E h i r k hi ⟨_, hk, .inl rfl, .inl hu⟩ ho]; rfl
  case template hE hr hp hv hw hf =>
    obtain ⟨h2, e⟩ := Pkg04State06.template_unsafe hE hr hp hv hw hf
    rw [e]; rfl
  case memo hE hr hp hv hw hf =>
    obtain ⟨h2, e⟩ := Pkg04State06.template_unsafe hE hr (by rw [hp]; decide) hv hw hf
    rw [e]; rfl
  case eager E h s raw v eq σ hk ho m hm =>
    have := (StateExt.inspect_unsafe E h hk).2 s raw v ho
    rcases hm with rfl | rfl
    · rw [this.1]; rfl
    · rw [this.2]; rfl
  case mode loaded _ _ _ _ _ _ _ _ _ _ hE hv hw hf =>
    obtain ⟨h2, e⟩ := Pkg04State06.mode_runes hE loaded hv hw hf
    rw [e]; rfl
  case define k _ eq σ hi hd => rw [Pkg04State08.define_fixed hi k hd]; rfl
  case defineNoValue eq σ hi hd =>
    simp only [Pkg04State08.defineY, hi, (Pkg04State08.fixed_iff _).2 (.inl hd), ite_true]; rfl
  case proxyDefine E h i r k d v eq σ hi hd hf hk hu ho =>
    rw [StateExt.unsafe_define E h i r k d v hi hd hf ⟨_, hk, .inl rfl, .inl hu⟩ ho]; rfl
  case eagerProxy E h i r k eq σ hi hk ho op hop m hm =>
    have key : ∀ h' : StateExt.H _, StateExt.prxAt h' i = some r → h'.rx = some .eager → ¬ r.version ∈ h'.owned →
        op h' = .ret (.err (.rt "state_unsafe_mutation") h') := by
      intro h' hi hk ho
      have hg : StateExt.Guarded h' := ⟨_, hk, .inr (.inr rfl), .inr rfl⟩
      rcases hop with ⟨v, rfl⟩ | rfl | ⟨d, v, hd, hf, rfl⟩
      · exact StateExt.unsafe_set E h' i r k v hi hg ho
      · exact StateExt.unsafe_delete E h' i r k hi hg ho
      · exact StateExt.unsafe_define E h' i r k d v hi hd hf hg ho
    rcases hm with rfl | rfl
    · rw [key h hi hk ho]; rfl
    · unfold StateExt.untrack
      rw [key { h with untrack := true } hi hk ho]; rfl
  case freeze hT hI hok hi hu hk ha hc =>
    obtain ⟨x, h', A, e, _, _, e'⟩ := Pkg04State08.freeze_throws hT hI hok hi hu hk
    rw [e, e' ha hc]; rfl
  case prototype J reflect _ _ _ h eq σ ho hv => rw [Pkg04State07.prototype_fixed J reflect ho hv h]; rfl
  case selfReference c n _ _ _ _ code hc hd hs hn hv hq =>
    rw [Pkg05DerivedEffects03.read_on_stack c n hs hn hv]
    simp [hd, ofExcept, hc]
  case selfAgain c n stk chk d st st' code hc hd hs hn hv h hq =>
    have hu : ∃ s, Pkg05DerivedEffects03.updD c (n + 1) stk chk d st = (s, some c.selfErr) := by
      show ∃ s, Pkg05DerivedEffects03.updStep c (Pkg05DerivedEffects03.updD c n) stk chk d st = _
      unfold Pkg05DerivedEffects03.updStep
      by_cases hk : d ∈ chk
      · rw [ite_eq_left hk]; exact ⟨_, rfl⟩
      · obtain ⟨h, ho⟩ := h.resolve_left hk
        have hdirty : Pkg05DerivedEffects03.isDirty (Pkg05DerivedEffects03.updD c n stk (d :: chk)) d st = (st', .dirty) := by
          unfold Pkg05DerivedEffects03.isDirty
          rw [ite_eq_right (by cases e : (st.ders d).val <;> simp_all), Pkg05DerivedEffects03.check_changed h]
        rw [ite_eq_right hk, hdirty]
        unfold Pkg05DerivedEffects03.exec
        simp [ho, hs]
    obtain ⟨s, hu⟩ := hu
    rw [Pkg05DerivedEffects03.getM_some hn hu]
    simp [Pkg05DerivedEffects03.Cfg.selfErr, hd, ofExcept, hc]
  case selfTeardown c n stk chk d st code hc hd hs hn hv h =>
    have hu : (Pkg05DerivedEffects03.updT c (n + 1) stk chk d st).2 = some c.selfErr := by
      show (Pkg05DerivedEffects03.updTStep c (Pkg05DerivedEffects03.updT c n) stk chk d st).2 = _
      unfold Pkg05DerivedEffects03.updTStep
      rw [ite_eq_right (by simp [hv])]
      by_cases hk : d ∈ chk
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        have hdirty : ∃ st', (if (st.ders d).val.isNone then (st, Pkg05DerivedEffects03.Chk.dirty)
            else Pkg05DerivedEffects03.checkT (Pkg05DerivedEffects03.updT c n stk (d :: chk)) (st.ders d).deps st) = (st', .dirty) := by
          rcases h.resolve_left hk with h | ⟨st', h⟩
          · exact ⟨st, by simp [h]⟩
          · by_cases hn : (st.ders d).val.isNone
            · exact ⟨st, by rw [ite_eq_left hn]⟩
            · exact ⟨st', by rw [ite_eq_right hn, h]⟩
        obtain ⟨st', e⟩ := hdirty
        rw [e]
        unfold Pkg05DerivedEffects03.execT
        simp [hs]
    rw [Pkg05DerivedEffects03.getT_some hn hu]
    simp [Pkg05DerivedEffects03.Cfg.selfErr, hd, ofExcept, hc]
  case derivedWrite up _ _ _ _ hp a hw =>
    rw [Pkg05DerivedEffects02.write_rejected up hp a hw]
    simp [Pkg05DerivedEffects02.throwErr, ofOut]
  case derivedCall g d c a _ hi v hv hw =>
    obtain ⟨x, e1, e2⟩ := Pkg05DerivedEffects02.unsafe_completion g d c a hi v hv hw
    simp [ofOut, e1, e2]
  case orphan hk td n fn st =>
    rw [(Pkg05DerivedEffects04.orphan_throws hk td n fn (fun _ => .throw .orphan) st).1]; rfl
  case unowned hk c d n fn st =>
    rw [(Pkg05DerivedEffects04.unowned_throws hk c d n fn (fun _ => .throw .orphan) st).1]; rfl
  case inTeardown hk a ar n fn st =>
    rw [(Pkg05DerivedEffects04.in_teardown_throws hk a ar n fn (fun _ => .throw .orphan) st).1]; rfl
  case updateDepth g Q k n _ hb hs _ he hd hh =>
    rw [Pkg05DerivedEffects06.depth_thrown g Q k n hb hs he hd hh]; rfl
  case pending hr _ _ _ _ _ _ hl hc he ha =>
    rw [(Pkg05DerivedEffects07.pending_throws_iff hr hl hc).2 ⟨he, ha⟩]; rfl
  case restReadonly Q reserved t k v h eq σ =>
    rw [(Pkg06Props07.assign_throws Q reserved t true k v h).2]; rfl
  case bindUndefined written x hb hv hf hx =>
    obtain ⟨a, e1, e2⟩ := (Pkg06Props04.bind_undefined_iff written hb hv (fun _ _ => ⟨x, hx⟩)).1.2 ⟨rfl, rfl, hf⟩
    simp only [ofOut, e1, e2]
  case inspectUnsafe C hC i I hI b w p hp op ho h1 σ1 hr =>
    rw [(Pkg06Props08.unsafe_in_callback C hC i I hI b w p hp ho hr).1]; rfl
  case inspectThunk C I w op ho h1 σ1 hr =>
    obtain ⟨⟨h2, e⟩, _⟩ := Pkg06Props08.unsafe_in_thunk C 0 I true w ho hr
    rw [e]; rfl
  case inspectExpression C hC i I ht hI b w vals cs h1 h2 e1 e2 op ho h3 σ3 hr =>
    rw [(Pkg06Props08.unsafe_in_expression C hC i I ht hI b w e1 e2 ho hr).1]; rfl
  case inspectUnowned E hl c I s ha hr =>
    obtain ⟨h1, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Pkg06Props09.Mode.live] using hl
    cases e : s.w.h.rx with
    | none => exact absurd e hr
    | some k => simp [Pkg06Props09.evalI, h1, h2, Pkg06Props09.validate, ha, e, ofExcept, ofSt]
  case inspectTeardown E hl c I s ha ht =>
    obtain ⟨h1, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Pkg06Props09.Mode.live] using hl
    cases e : c.ae with
    | none => exact absurd e ha
    | some a => simp [Pkg06Props09.evalI, h1, h2, Pkg06Props09.validate, ht, e, ofExcept, ofSt]
  case inspectOrphan E hl c I s ha hr => rw [Pkg06Props09.inspect_orphan E hl c I s ha hr]; rfl
  case setDerived E h s raw v eq σ ho hk hu =>
    rw [StateExt.unsafe_var E h s raw v ⟨_, hk, .inl rfl, .inl hu⟩ ho]; rfl
  case setRun hi hd hf k ha ho hk hq =>
    rw [(Pkg07Reactivity09.unsafe_run hi hd hf (hq.imp (·.2) (·.2)) ha ho).2 (hk _)]; rfl
  case depth g hg st s hi ht hr hu w o fuel hs hq =>
    obtain ⟨s', e', _⟩ := Pkg07Reactivity04.depth_thrown hg hi ht hr hu w
    obtain ⟨n, e⟩ := e'
    simp only [Pkg07Reactivity04.runOp] at hs
    have e := e (max n fuel) (Nat.le_max_left _ _)
    simp only [Pkg07Reactivity04.runOp] at e
    obtain ⟨t, ht1, ht2⟩ := Option.map_eq_some_iff.1 hs
    rw [Pkg07Reactivity04.goB_mono g (Nat.le_max_right n fuel) ht1] at e
    obtain ⟨-, rfl⟩ := Prod.mk.inj ht2
    obtain ⟨-, h2⟩ := Prod.mk.inj (Option.some.inj e)
    rw [h2]
    cases w <;> rfl
  case depthBoundary hg st s hi hs hl hh b hd hb hr fuel hf hq =>
    obtain ⟨⟨l, e⟩, _⟩ := Pkg07Reactivity04.depth_boundary hg hi hs hl hh hd hb hr (Pkg07Reactivity04.run_goB _ hf)
    rw [e, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [ofPass, ofBatch]

end SvelteStatic.Pkg00Front17
