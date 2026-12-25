/-
  Annex D.1, package 06-props-04: InitializeProp (sec-initializeprop).

  * `init_outcome`: the completion of InitializeProp, by the value of the props object, the setter and the fallback;
  * `init_evaluates`: the fallback expression is evaluated once, before InitializeProp completes;
  * `bound_accessor`, `bound_getter`, `bound_proxy`: IsBoundProp for the forms of a props object.

  Clause references: sec-initializeprop, sec-fallbackvalue, sec-props-conventions, props.fallback.init,
  bindable.bind-undefined, bindable.fallback.unbound.
-/
import SvelteReactivity.Pkg06Props04Reads

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type} [DecidableEq P] {g : Graph P} {n0 : Nat} {D : Nat → Bool} {u : P} {R : Ref P}

/-! ### IsBoundProp -/

/-- An own accessor with a setter in the last layer (every `bind:` directive, since the bindings are added last, or an object
  passed to `mount`) is bound, and its getter is the [[Get]] of the key. -/
theorem bound_accessor (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (ls : List (Layer P)) (ds : List (String × Def P))
    (key : String) (c : Code P) (set : JV P → Code P) (h : lastDef ds key = some (.accessor c set)) (st : St P) (r : Run P) :
    isBound N up m u (.layers (ls ++ [.static ds])) key st r = (.ok true, st, r) ∧
      (PropsObj.layers (ls ++ [.static ds])).get u key = c := by
  refine ⟨?_, get_static u ls ds key _ h⟩
  simp [isBound, boundL, h]

/-- A value or a getter without a setter in the last layer is not bound. -/
theorem bound_getter (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (ls : List (Layer P)) (ds : List (String × Def P))
    (key : String) (d : Def P) (hd : ∀ c set, d ≠ .accessor c set) (h : lastDef ds key = some d) (st : St P) (r : Run P) :
    isBound N up m u (.layers (ls ++ [.static ds])) key st r = (.ok false, st, r) := by
  cases d with
  | accessor c set => exact absurd rfl (hd c set)
  | val v => simp [isBound, boundL, h]
  | getter c => simp [isBound, boundL, h]

/-- A props object that does not have the key is not bound for it. -/
theorem bound_absent (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (ds : List (String × Def P)) (key : String)
    (h : lastDef ds key = none) (st : St P) (r : Run P) :
    isBound N up m u (.layers [.static ds]) key st r = (.ok false, st, r) ∧ (PropsObj.layers [.static ds]).get u key = .ret .undef := by
  simp [isBound, boundL, h, PropsObj.get, getL]

/-- A state proxy passed as the props object: a key is bound exactly if the proxy has it, and its [[Get]] reads the
  property of the proxy. -/
theorem bound_proxy (N : Ora P) (up : Nat → St P → St P) (m : Mode) (u : P) (cell : String → Nat) (key : String) (st : St P) (r : Run P) :
    (isBound N up m u (.proxy cell) key st r).1 = .ok (!(decide (st.d.sval (cell key) = .prim u))) ∧
      (exec N up m ((PropsObj.proxy cell).get u key) st r).res =
        .ok (if st.d.sval (cell key) = .prim u then .undef else st.d.sval (cell key)) := by
  constructor
  · simp [isBound, exec_getC, Pkg05DerivedEffects02.readSig, Except.map]
  · have h : (exec N up m (getC (.src (cell key)) : Code P) st r).res = .ok (st.d.sval (cell key)) := by
      simp [exec_getC, Pkg05DerivedEffects02.readSig]
    simp only [PropsObj.get]
    rw [exec_andThen_ok h]; rfl

/-! ### The outcome -/

/-- The start of InitializeProp: IsBoundProp completed with `b` in the state `s`, and the [[Get]] of step 3 is
  performed there. -/
def Begins (g : Graph P) (m : Mode) (u : P) (R : Ref P) (st : St P) (r : Run P) (b : Bool) (s : St P) (rs : Run P) : Prop :=
  boundOf g.N (upd g) m u R (makeD R.fd st) r = (.ok b, s, rs)

/-- A bound prop is declared with `$bindable`. -/
theorem Begins.bindable {m : Mode} {st s : St P} {r rs : Run P} {b : Bool} (h : Begins g m u R st r b s rs) (hb : b = true) :
    R.bindable = true := by
  unfold Begins boundOf at h
  split at h
  · assumption
  · simp only [Prod.mk.injEq, Except.ok.injEq] at h; rw [hb] at h; exact absurd h.1 (by simp)

/-- **The completion of InitializeProp** (sec-initializeprop). Let the [[Get]] complete with `v`, and FallbackValue, if it is
  needed, complete normally. Then InitializeProp throws a new error with code `props_invalid_value` if the prop is bound,
  `v` is `undefined` and there is a fallback expression, and completes normally otherwise. In the second case the reference
  has a [[Local]] exactly if the prop is written and not bound. -/
theorem init_outcome {m : Mode} {st s : St P} {r rs : Run P} {b : Bool} (written : Bool) (hb : Begins g m u R st r b s rs) {v : JV P}
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok v)
    (hf : v = .undef → R.fallback.isSome = true →
      ∃ x, (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).res = .ok x) :
    let i := initProp g.N (upd g) m u R written st r
    i.setter = b ∧
    ((b = true ∧ v = .undef ∧ R.fallback.isSome = true) →
      ∃ a, i.out.res = .error (.obj a) ∧ i.out.st.heap[a]? = some (.err "props_invalid_value")) ∧
    (¬(b = true ∧ v = .undef ∧ R.fallback.isSome = true) → i.out.res = .ok .undef ∧ i.isLocal = (written && !b)) := by
  intro i
  have e : i = initRest g.N (upd g) m u R written b s rs := by
    show initProp g.N (upd g) m u R written st r = _
    unfold Begins at hb
    simp only [initProp, hb]
  rw [e]
  unfold initRest
  simp only [hv]
  by_cases h : v = .undef ∧ R.fallback.isSome = true
  · obtain ⟨x, hx⟩ := hf h.1 h.2
    simp only [h, and_self, ite_true, hx]
    cases b
    · simp
    · simp [throwErr]
  · simp only [h, ite_false, and_false, false_implies, not_false_iff, true_implies, and_self, true_and]

/-- UpdateDerived evaluated the derived: it has a value. -/
theorem read_evaluates (g : Graph P) (d : Nat) {st : St P} (hi : Inv g.N st) (h : st.d.runs d = 0) : (readSt g d st).d.runs d = 1 := by
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hi
  cases ho with
  | kept _ h1 => exact absurd ((hi.none_iff d).2 h) h1
  | evaluated _ _ _ _ _ h1 => rw [h1.runs]; show st.d.runs d + 1 = 1; omega

/-- **The fallback expression is evaluated during initialization** (props.fallback.init). When the [[Get]] of InitializeProp
  completes with `undefined`, there is a fallback, and FallbackDerived was not evaluated before, its function has been called
  exactly once when InitializeProp completes, normally or not, whatever the function does. -/
theorem init_evaluates {m : Mode} {st s : St P} {r rs : Run P} {b : Bool} (written : Bool) (hb : Begins g m u R st r b s rs)
    (hf : R.fallback.isSome = true) (hbl : m.below R.fd = true) (hi : Inv g.N (exec g.N (upd g) m (R.get u) s rs).st)
    (hv : (exec g.N (upd g) m (R.get u) s rs).res = .ok .undef)
    (hmd : (exec g.N (upd g) m (R.get u) s rs).st.made R.fd = true) (h0 : (exec g.N (upd g) m (R.get u) s rs).st.d.runs R.fd = 0) :
    (initProp g.N (upd g) m u R written st r).out.st.d.runs R.fd = 1 := by
  unfold Begins at hb
  simp only [initProp, hb]
  unfold initRest
  simp only [hv, hf, and_self, ite_true]
  obtain ⟨a1, _⟩ := readSig_der g (m := m) true (exec g.N (upd g) m (R.get u) s rs).run hmd hbl
  have h1 : (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) s rs).st (exec g.N (upd g) m (R.get u) s rs).run).st.d.runs R.fd = 1 := by
    unfold fallbackRead; rw [exec_getC, a1]; exact read_evaluates g _ hi h0
  have h2 : ∀ b (st : St P), (makeLocal R b st).d = st.d := fun b st => by
    unfold makeLocal; split
    · split <;> rfl
    · rfl
  split
  · exact h1
  · split
    · exact h1
    · dsimp only; rw [h2]; exact h1

end SvelteReactivity.Pkg06Props04
