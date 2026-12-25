/-
  Annex D.1, package 04-state-05: the requirements on state variables as statements about every
  program (`eval`): the value of a declaration, the assignments with every operator, their values, and
  raw state variables.

  `Evals ex sl h σ v sl' h' A σ'` says that, from the bindings `sl`, the memory `h` and the values `σ` of
  the sources, the evaluation of `ex` completes with the value `v`, and what it leaves; `A` is the
  list of the reads and writes that it performed. The operands of every theorem are arbitrary
  expressions, described by such a run.

  Clause references: sec-initializestatedeclarator, sec-initializestatevariable, sec-state-runtime-client,
  sec-state-equality, sec-state-raw, sec-checkmutation, state.decl.initial-value, state.decl.write,
  state.decl.logical-assignment, state.decl.compound, state.decl.assignment-value, state.raw.no-proxy.
-/
import SvelteReactivity.Pkg04State05Steps

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] (E : Env P) (C : Prog P) (n : Nat) (eq : Nat → SV P → SV P → Bool)

/-- The evaluation of `ex` completes with `v`; `A` lists its reads and writes of sources. -/
def Evals (ex : Ex P) (sl : Slots) (h : H P) (σ : Nat → SV P) (v : XJ P) (sl' : Slots) (h' : H P)
    (A : List (Prg.Act (SV P))) (σ' : Nat → SV P) : Prop :=
  (eval E C n ex sl h).exec eq σ = ((.ok v h', sl'), A, σ')

/-- What follows an expression that completes. -/
theorem Evals.then {ex : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} {v : XJ P}
    {A : List (Prg.Act (SV P))} (H : Evals E C n eq ex sl h σ v sl1 h1 A σ1) {β : Type} (f : XJ P → X P β) :
    (X.bind (evalF E C (callN E C n) ex) f sl h).exec eq σ =
      (((f v sl1 h1).exec eq σ1).1, A ++ ((f v sl1 h1).exec eq σ1).2.1, ((f v sl1 h1).exec eq σ1).2.2) :=
  X.exec_ok H

/-- The Sets that a run performed: the sources with their new values, in order. -/
def setsOf {S : Type} : List (Prg.Act S) → List (Nat × S)
  | [] => []
  | .set s v :: l => (s, v) :: setsOf l
  | .get _ :: l => setsOf l
  | .peek _ :: l => setsOf l

theorem setsOf_append {S : Type} : ∀ l l' : List (Prg.Act S), setsOf (l ++ l') = setsOf l ++ setsOf l'
  | [], _ => rfl
  | .set s v :: l, l' => congrArg ((s, v) :: ·) (setsOf_append l l')
  | .get _ :: l, l' => setsOf_append l l'
  | .peek _ :: l, l' => setsOf_append l l'

/-- [[Equals]] of the sources is StrictEquals (sec-createsource, state.equality.strict). -/
def Strict : Prop := ∀ s v w, eq s v w = svEq E.O v w

/-- Set(s, w) or Set(s, CreateStateProxy(w)) was performed (state.decl.write), from the memory `h` and
  the values `σ`: `pv` is the value given to Set. -/
structure Stores (raw : Bool) (s : Nat) (w : XJ P) (h : H P) (σ : Nat → SV P) (pv : XJ P) (h' : H P)
    (σ' : Nat → SV P) : Prop where
  conv : conv E raw w h = .ret (.ok pv h')
  spec : Conv E raw w h pv h'
  sources : σ' = setTo E.O h σ s (.js pv)

/-- What Set(s, pv) performs from the memory `h` and the values `σ` (sec-set, sec-internalset): the value of
  `s` is compared with `pv`, and written when StrictEquals finds them different. -/
def setActs (s : Nat) (pv : XJ P) (h : H P) (σ : Nat → SV P) : List (Prg.Act (SV P)) :=
  .peek s :: (if svEq E.O (.js pv) (cur h σ s) = false then [.set s (.js pv)] else [])

theorem setsOf_setActs (s : Nat) (pv : XJ P) (h : H P) (σ : Nat → SV P) :
    setsOf (setActs E s pv h σ) = if svEq E.O (.js pv) (cur h σ s) = false then [(s, .js pv)] else [] := by
  unfold setActs; simp only [setsOf]; split <;> rfl

/-- The reads of `s` that one evaluation of a variable performs (state.decl.read): no Set, and one Get
  when the read is tracked. -/
def ReadActs (s : Nat) (h : H P) (A : List (Prg.Act (SV P))) : Prop :=
  setsOf A = [] ∧ (h.untrack = false → s ∉ h.owned → A = [.get s])

variable {E C n eq}

namespace Stores
variable {raw : Bool} {s : Nat} {w pv : XJ P} {h h' : H P} {σ σ' : Nat → SV P}

/-- The value of the variable after the Set: `pv`, or the value it had when StrictEquals finds it equal
  to `pv` (state.equality.strict). -/
theorem value (H : Stores E raw s w h σ pv h' σ') (hs : s < h.nsrc) :
    cur h' σ' s = if svEq E.O (.js pv) (cur h σ s) = false then .js pv else cur h σ s := by
  have h1 : cur h' σ' s = cur h σ' s := H.spec.cur σ' hs
  rw [h1, H.sources]; exact cur_setTo E.O h σ s pv

/-- A value that is not a primitive is stored exactly. -/
theorem value_obj (H : Stores E raw s w h σ pv h' σ') (hs : s < h.nsrc) (hp : ∀ p, pv ≠ .prim p) :
    val h' σ' s = pv := by
  unfold val; rw [H.value hs]
  split
  · rfl
  · rename_i hc
    rw [show cur h σ s = .js pv from svEq_obj (O := E.O) hp (by simpa using hc)]; rfl

/-- No other source changes. -/
theorem others (H : Stores E raw s w h σ pv h' σ') {t : Nat} (ht : t ≠ s) (hl : t < h.nsrc) :
    cur h' σ' t = cur h σ t := by
  have h1 : cur h' σ' t = cur h σ' t := H.spec.cur σ' hl
  rw [h1, H.sources]; unfold cur; rw [setTo_ne _ _ _ _ _ _ ht]

end Stores

/-! ### Reads -/

/-- **A read of a state variable** (state.decl.read) is one Get of its source and gives its current value. -/
theorem read_exec {x : Nm} {sl : Slots} {s : Nat} (hx : sl.at x = some s) (h : H P) (σ : Nat → SV P) :
    ∃ A, Evals E C n eq (.read x) sl h σ (val h σ s) sl h A σ ∧
      (h.untrack = false → s ∉ h.owned → A = [.get s]) := by
  by_cases hq : h.untrack = true ∨ s ∈ h.owned
  · refine ⟨[.peek s], ?_, fun h1 h2 => ?_⟩
    · unfold Evals eval
      simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]
    · rcases hq with hq | hq
      · rw [h1] at hq; cases hq
      · exact absurd hq h2
  · refine ⟨[.get s], ?_, fun _ _ => rfl⟩
    unfold Evals eval
    simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]

/-- A read of a variable performs no Set, and is one Get of its source when it is tracked. -/
theorem read_sets {x : Nm} {sl : Slots} {s : Nat} (hx : sl.at x = some s) (h : H P)
    (σ : Nat → SV P) : ∃ A, Evals E C n eq (.read x) sl h σ (val h σ s) sl h A σ ∧ setsOf A = [] ∧
      (h.untrack = false → s ∉ h.owned → A = [.get s]) := by
  by_cases hq : h.untrack = true ∨ s ∈ h.owned
  · refine ⟨[.peek s], ?_, rfl, fun h1 h2 => ?_⟩
    · unfold Evals eval
      simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]
    · rcases hq with hq | hq
      · rw [h1] at hq; cases hq
      · exact absurd hq h2
  · refine ⟨[.get s], ?_, rfl, fun _ _ => rfl⟩
    unfold Evals eval
    simp [evalF, readVar, hx, X.lift, getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]

/-! ### The assignment of a variable -/

/-- The assignment of a variable that has a source, where CheckMutation passes. -/
theorem putVar_exec (hEq : Strict E eq) {x : Nm} {sl : Slots} {s : Nat} (hx : sl.at x = some s) {h : H P}
    (hs : s < h.nsrc) (hw : MayWrite s h) (σ : Nat → SV P) (w : XJ P) :
    ∃ pv h' σ', (putVar E C.raw x w sl h).exec eq σ = ((.ok pv h', sl),
        .peek s :: (if svEq E.O (.js pv) (cur h σ s) = false then [.set s (.js pv)] else []), σ') ∧
      Stores E (C.raw x) s w h σ pv h' σ' := by
  obtain ⟨pv, h', h1, h2, h3⟩ := setVarX_exec E eq σ (C.raw x) w hs hw (hEq s)
  refine ⟨pv, h', _, ?_, h1, h2, rfl⟩
  unfold putVar; rw [hx]
  simp only
  rw [X.lift_exec, h3]

/-- Where CheckMutation fails, the assignment throws and changes nothing (sec-checkmutation). -/
theorem putVar_unsafe {x : Nm} {sl : Slots} {s : Nat} (hx : sl.at x = some s) {h : H P}
    (hw : checkMutation s h = .ret (.err (.rt "state_unsafe_mutation") h)) (w : XJ P) :
    putVar E C.raw x w sl h = .ret (.err (.rt "state_unsafe_mutation") h, sl) := by
  unfold putVar; rw [hx]
  simp only [X.lift]
  rw [setVarX_unsafe E _ _ hw]; rfl

/-- **`v = right`** (req state.decl.write, req state.decl.assignment-value). For every right operand,
  whatever it evaluates to and changes, the assignment performs, after it, Set(s, CreateStateProxy(w))
  for a variable declared with `$state` and Set(s, w) for a raw one (`Stores`), and nothing else; its
  value is the value that it gave to Set. -/
theorem assign_exec (hEq : Strict E eq) {x : Nm} {r : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P}
    {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) {s : Nat}
    (hx : sl1.at x = some s) (hs : s < h1.nsrc) (hw : MayWrite s h1) :
    ∃ pv h' σ', Evals E C n eq (.asg x r) sl h σ pv sl1 h'
        (A ++ .peek s :: (if svEq E.O (.js pv) (cur h1 σ1 s) = false then [.set s (.js pv)] else [])) σ' ∧
      Stores E (C.raw x) s w h1 σ1 pv h' σ' := by
  obtain ⟨pv, h', σ', h2, h3⟩ := putVar_exec (C := C) hEq hx hs hw σ1 w
  refine ⟨pv, h', σ', ?_, h3⟩
  show (X.bind (evalF E C (callN E C n) r) (fun v => putVar E C.raw x v) sl h).exec eq σ = _
  rw [hr.then, h2]

/-- An assignment to a `$state` variable stores a state proxy for a plain object or array, and every
  other value as it is (state.decl.write). -/
theorem write_state {s : Nat} {w pv : XJ P} {h h' : H P} {σ σ' : Nat → SV P}
    (H : Stores E false s w h σ pv h' σ') :
    (isStateProxy E w = false → (kindOf E h.objs w = some .plain ∨ kindOf E h.objs w = some .array) →
      ∃ i r, pv = .prx i ∧ prxAt h' i = some r ∧ r.target = w ∧ prxAt h i = none) ∧
    ((isStateProxy E w = true ∨ (kindOf E h.objs w ≠ some .plain ∧ kindOf E h.objs w ≠ some .array)) → pv = w) := by
  refine ⟨fun h1 h2 => ?_, fun h1 => (H.spec.same (.inr h1)).1⟩
  obtain ⟨h3, r, h4, h5⟩ := H.spec.proxied rfl h1 h2
  exact ⟨_, r, h3, by simp [prxAt, h4], h5, by simp [prxAt]⟩

/-- **The value of an assignment** (req state.decl.assignment-value). Let `pv` be the value of `v = right`
  for a `$state` variable where `right` evaluates to `w`. It is the value stored in the source: exactly,
  when it is not a primitive, and otherwise equal by StrictEquals to the primitive that the source
  holds afterwards. When `w` is a plain object or an array it is a new state proxy of `w`, not `w`. -/
theorem assignment_value (hEq : Strict E eq) {x : Nm} (hraw : C.raw x = false) {r : Ex P} {sl sl1 : Slots}
    {h h1 : H P} {σ σ1 : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) {s : Nat}
    (hx : sl1.at x = some s) (hs : s < h1.nsrc) (hw : MayWrite s h1) :
    ∃ pv h' σ' A', Evals E C n eq (.asg x r) sl h σ pv sl1 h' A' σ' ∧
      ((∀ p, pv ≠ .prim p) → val h' σ' s = pv) ∧
      (cur h' σ' s = .js pv ∨ svEq E.O (.js pv) (cur h' σ' s) = true) ∧
      (isStateProxy E w = false → (kindOf E h1.objs w = some .plain ∨ kindOf E h1.objs w = some .array) →
        pv ≠ w ∧ val h' σ' s = pv ∧ ∃ i q, pv = .prx i ∧ prxAt h' i = some q ∧ q.target = w) := by
  obtain ⟨pv, h', σ', h2, h3⟩ := assign_exec hEq hr hx hs hw
  rw [hraw] at h3
  refine ⟨pv, h', σ', _, h2, h3.value_obj hs, ?_, fun h4 h5 => ?_⟩
  · rw [h3.value hs]
    split
    · exact .inl rfl
    · rename_i hc; exact .inr (by simpa using hc)
  · obtain ⟨i, q, rfl, h6, h7, _⟩ := (write_state h3).1 h4 h5
    refine ⟨fun he => ?_, h3.value_obj hs (fun p => by simp), i, q, rfl, h6, h7⟩
    rw [← he] at h4; cases h4

/-! ### Declarations -/

/-- InitializeStateVariable (sec-initializestatevariable) from a fresh memory: a new source that holds the
  converted value, bound to the name. No source is read or written. -/
theorem initVar_exec {x : Nm} (sl : Slots) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) (w : XJ P) :
    ∃ pv h1 h', conv E (C.raw x) w h = .ret (.ok pv h1) ∧ Conv E (C.raw x) w h pv h1 ∧
      initVar E C.raw x w sl h = .ret (.ok () h', sl.put x h1.nsrc) ∧
      h' = { h1 with nsrc := h1.nsrc + 1, owned := if inReaction h1 then h1.owned ++ [h1.nsrc] else h1.owned,
                     inits := h1.inits ++ [(h1.nsrc, .js pv)] } ∧
      cur h' σ h1.nsrc = .js pv ∧ Fresh h' σ := by
  obtain ⟨pv, h1, h2, h3⟩ := conv_ret E (C.raw x) w h
  have hf1 := h3.fresh h2 hf
  have hsv : stateVar E (C.raw x) w h = .ret (.ok h1.nsrc { h1 with
      nsrc := h1.nsrc + 1, owned := if inReaction h1 then h1.owned ++ [h1.nsrc] else h1.owned,
      inits := h1.inits ++ [(h1.nsrc, .js pv)] }) := by
    unfold stateVar
    unfold conv at h2
    cases hr : C.raw x <;> rw [hr] at h2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at h2 ⊢ <;>
      simp only [M.bind_eq, M.bind] <;> (first | rw [h2] | (change (M.pure w h).bind _ = _; rw [h2])) <;> rfl
  refine ⟨pv, h1, _, h2, h3, ?_, rfl, ?_, ?_⟩
  · unfold initVar; rw [hsv]; rfl
  · unfold cur
    rw [hf1.unset _ (Nat.le_refl _)]
    simp only [M.resolve]
    exact initOf_append_fresh _ _ _ (fun q hq => Nat.ne_of_lt (hf1.inits q hq))
  · have := FreshOp.newSrc (SV.js pv) (inReaction h1) (fun _ _ _ => true) σ h1 hf1
    exact this

/-- **The value of a state variable** (req state.decl.initial-value). For every initial argument, after
  the declaration the variable has a new source, and reading it gives the value of the argument: the
  value itself for a raw variable and for a value that CreateStateProxy returns as it is (every
  primitive, `undefined`), a state proxy of it for a plain object or an array. -/
theorem decl_value {x : Nm} {r : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} {w : XJ P}
    {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) (hf : Fresh h1 σ1) :
    ∃ pv s h' A', Evals E C n eq (.seq (.decl x r) (.read x)) sl h σ pv (sl1.put x s) h' A' σ1 ∧
      h1.nsrc ≤ s ∧ s < h'.nsrc ∧ (sl1.put x s).at x = some s ∧
      ((C.raw x = true ∨ isStateProxy E w = true ∨
        (kindOf E h1.objs w ≠ some .plain ∧ kindOf E h1.objs w ≠ some .array)) → pv = w) ∧
      (C.raw x = false → isStateProxy E w = false →
        (kindOf E h1.objs w = some .plain ∨ kindOf E h1.objs w = some .array) →
        ∃ i q, pv = .prx i ∧ prxAt h' i = some q ∧ q.target = w) := by
  obtain ⟨pv, h2, h', _, hc, hi, hh, hv, _⟩ := initVar_exec (C := C) (E := E) (x := x) sl1 hf w
  have hx : (sl1.put x h2.nsrc).at x = some h2.nsrc := by cases x <;> simp [Slots.put, Slots.at]
  obtain ⟨A', hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx h' σ1
  refine ⟨pv, h2.nsrc, h', A ++ ([] ++ A'), ?_, hc.nsrc, by rw [hh]; exact Nat.lt_succ_self _, hx,
    fun hq => (hc.same hq).1, fun a b c => ?_⟩
  · have hd : Evals E C n eq (.decl x r) sl h σ .undef (sl1.put x h2.nsrc) h' A σ1 := by
      show (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (initVar E C.raw x v) (fun _ => X.pure XJ.undef)) sl h).exec eq σ = _
      rw [hr.then]
      simp [X.bind, hi, Prg.exec, X.pure]
    have hval : val h' σ1 h2.nsrc = pv := by unfold val; rw [hv]; rfl
    rw [hval] at hrd
    have hrd' : (evalF E C (callN E C n) (.read x) (sl1.put x h2.nsrc) h').exec eq σ1 = _ := hrd
    show (X.bind (evalF E C (callN E C n) (.decl x r)) (fun _ => evalF E C (callN E C n) (.read x)) sl h).exec eq σ = _
    rw [hd.then]
    simp only [List.nil_append]
    rw [hrd']
  · obtain ⟨h3, q, h4, h5⟩ := hc.proxied a b c
    exact ⟨_, q, h3, by rw [hh]; simp [prxAt, h4], h5⟩

/-- **A rune call without an argument** (req state.decl.initial-value): the variable is `undefined`. -/
theorem decl_undefined (x : Nm) (sl : Slots) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) :
    ∃ s h' A', Evals E C n eq (.seq (.decl0 x) (.read x)) sl h σ .undef (sl.put x s) h' A' σ ∧
      h.nsrc ≤ s ∧ (sl.put x s).at x = some s := by
  obtain ⟨pv, h2, h', _, hc, hi, _, hv, _⟩ := initVar_exec (C := C) (E := E) (x := x) sl hf .undef
  obtain ⟨rfl, rfl⟩ := hc.same (.inr (.inr ⟨by simp [kindOf], by simp [kindOf]⟩))
  have hx : (sl.put x h2.nsrc).at x = some h2.nsrc := by cases x <;> simp [Slots.put, Slots.at]
  obtain ⟨A', hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx h' σ
  have hval : val h' σ h2.nsrc = .undef := by unfold val; rw [hv]; rfl
  rw [hval] at hrd
  refine ⟨h2.nsrc, h', A', ?_, Nat.le_refl _, hx⟩
  have hd : Evals E C n eq (.decl0 x) sl h2 σ .undef (sl.put x h2.nsrc) h' [] σ := by
    show (X.bind (initVar E C.raw x .undef) (fun _ => X.pure XJ.undef) sl h2).exec eq σ = _
    simp [X.bind, hi, Prg.exec, X.pure]
  have hrd' : (evalF E C (callN E C n) (.read x) (sl.put x h2.nsrc) h').exec eq σ = _ := hrd
  show (X.bind (evalF E C (callN E C n) (.decl0 x)) (fun _ => evalF E C (callN E C n) (.read x)) sl h2).exec eq σ = _
  rw [hd.then, hrd']; rfl

/-! ### Compound assignment and update expressions -/

/-- **`v op= right`** (req state.decl.compound). The run is, in this order: the read `A0` of the variable,
  which gives the current value `a`; the right operand, which evaluates to `b`; the operator, which gives
  the primitive `q` from `a` and `b`; and Set(s, q) (`setActs`). `q` is the value of the expression. A right
  operand that assigns the variable does not change `a`. -/
theorem compound_exec (hEq : Strict E eq) {x : Nm} {op : String} {r : Ex P} {sl sl1 : Slots} {s0 s : Nat}
    {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} (hx0 : sl.at x = some s0) {b : XJ P} {q : P}
    {A A2 : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ b sl1 h1 A σ1)
    (hop : (C.js.bin op (val h σ s0) b h1).exec eq σ1 = (.ok (.prim q) h2, A2, σ2))
    (hx : sl1.at x = some s) (hs : s < h2.nsrc) (hw : MayWrite s h2) :
    ∃ (σ' : Nat → SV P) (A0 : List (Prg.Act (SV P))), ReadActs s0 h A0 ∧
      Evals E C n eq (.comp x op r) sl h σ (.prim q) sl1 h2 (A0 ++ (A ++ (A2 ++ setActs E s (.prim q) h2 σ2))) σ' ∧
      σ' = setTo E.O h2 σ2 s (.js (.prim q)) ∧
      cur h2 σ' s = if svEq E.O (.js (.prim q)) (cur h2 σ2 s) = false then .js (.prim q) else cur h2 σ2 s := by
  obtain ⟨A0, hrd, hA0⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx0 h σ
  obtain ⟨pv, h', σ', h3, h4⟩ := putVar_exec (C := C) hEq hx hs hw σ2 (.prim q)
  obtain ⟨rfl, rfl⟩ := h4.spec.same (.inr (.inr ⟨by simp [kindOf], by simp [kindOf]⟩))
  refine ⟨σ', A0, hA0, by
    have hrd' : (readVar x sl h).exec eq σ = _ := hrd
    show (X.bind (readVar x) (fun a => X.bind (evalF E C (callN E C n) r) (fun b =>
        X.bind (X.lift (C.js.bin op a b)) (fun v => putVar E C.raw x v))) sl h).exec eq σ = _
    rw [X.exec_ok hrd', hr.then, X.exec_ok (by rw [X.lift_exec, hop]), h3]
    rfl
    , h4.sources, h4.value hs⟩

/-- **`v++`, `v--`, `++v`, `--v`** (req state.decl.compound): the variable is read, the numeric value `m` of
  its value (ToNumeric) plus or minus one is given to Set, and nothing else is performed; the value of the expression is the new
  value for the prefix form and the old numeric value for the postfix form. -/
theorem update_exec (hEq : Strict E eq) {x : Nm} (inc pre : Bool) {sl : Slots} {s : Nat} {h h1 : H P}
    {σ σ1 : Nat → SV P} (hx : sl.at x = some s) {m : XJ P} {q : P} {A1 : List (Prg.Act (SV P))}
    (hnum : (C.js.numeric (val h σ s) h).exec eq σ = (.ok m h1, A1, σ1)) (hst : C.js.step inc m = .prim q)
    (hs : s < h1.nsrc) (hw : MayWrite s h1) :
    ∃ σ' A0, ReadActs s h A0 ∧ Evals E C n eq (.upd x inc pre) sl h σ (if pre then .prim q else m) sl h1
        (A0 ++ (A1 ++ setActs E s (.prim q) h1 σ1)) σ' ∧
      σ' = setTo E.O h1 σ1 s (.js (.prim q)) ∧
      cur h1 σ' s = if svEq E.O (.js (.prim q)) (cur h1 σ1 s) = false then .js (.prim q) else cur h1 σ1 s := by
  obtain ⟨A0, hrd, hA0⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx h σ
  obtain ⟨pv, h', σ', h3, h4⟩ := putVar_exec (C := C) hEq hx hs hw σ1 (.prim q)
  obtain ⟨rfl, rfl⟩ := h4.spec.same (.inr (.inr ⟨by simp [kindOf], by simp [kindOf]⟩))
  refine ⟨σ', A0, hA0, by
    have hrd' : (readVar x sl h).exec eq σ = _ := hrd
    show (X.bind (readVar x) (fun a => X.bind (X.lift (C.js.numeric a)) (fun n =>
        X.bind (putVar E C.raw x (C.js.step inc n)) (fun v => X.pure (if pre then v else n)))) sl h).exec eq σ = _
    rw [← hst] at h3
    rw [X.exec_ok hrd', X.exec_ok (by rw [X.lift_exec, hnum]), X.exec_ok h3]
    simp only [X.pure_exec, List.append_nil]
    rw [hst]
    rfl
    , h4.sources, h4.value hs⟩

/-! ### Logical assignment -/

/-- **A logical assignment that evaluates its right operand** (req state.decl.logical-assignment): `&&=`
  when the current value is truthy, `||=` when it is falsy, `??=` when it is nullish. The right operand
  is evaluated, after the read of the variable, and its value is stored as by `=`, with one Set
  (`setActs`); the value of the expression is the value given to Set. -/
theorem logic_takes (hEq : Strict E eq) {x : Nm} {op : LOp} {r : Ex P} {sl sl1 : Slots} {s0 s : Nat} {h h1 : H P}
    {σ σ1 : Nat → SV P} (hx0 : sl.at x = some s0) (ht : op.takes C.js (val h σ s0) = true) {w : XJ P}
    {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) (hx : sl1.at x = some s)
    (hs : s < h1.nsrc) (hw : MayWrite s h1) :
    ∃ pv h' σ' A0, ReadActs s0 h A0 ∧
      Evals E C n eq (.logic x op r) sl h σ pv sl1 h' (A0 ++ (A ++ setActs E s pv h1 σ1)) σ' ∧
      Stores E (C.raw x) s w h1 σ1 pv h' σ' := by
  obtain ⟨A0, hrd, hA0⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx0 h σ
  obtain ⟨pv, h', σ', h3, h4⟩ := putVar_exec (C := C) hEq hx hs hw σ1 w
  refine ⟨pv, h', σ', A0, hA0, by
    have hrd' : (readVar x sl h).exec eq σ = _ := hrd
    show (X.bind (readVar x) (fun a =>
        if op.takes C.js a then X.bind (evalF E C (callN E C n) r) (fun v => putVar E C.raw x v) else putVar E C.raw x a) sl h).exec eq σ = _
    rw [X.exec_ok hrd']
    simp only [ht, ite_true]
    rw [hr.then, h3]
    rfl
    , h4⟩

/-- **A logical assignment that short-circuits** (req state.decl.logical-assignment): for every right
  operand, which is not evaluated (no hypothesis is made about it, it may throw), the run is the read of
  the variable, which gives its current value `a`, and Set(s, a) (`setActs`), which performs CheckMutation
  (`hw`); the expression has the value `a`. When
  `a` is a value that the variable can hold (`hst`: what `=` or the declaration stored, `Conv.stable`),
  nothing changes, unless StrictEquals does not find `a` equal to itself: when `a` is `NaN`, the Set is a
  change (state.equality.strict). -/
theorem logic_short (hEq : Strict E eq) {x : Nm} {op : LOp} (r : Ex P) {sl : Slots} {s : Nat} {h : H P}
    {σ : Nat → SV P} (hx : sl.at x = some s) (ht : op.takes C.js (val h σ s) = false) (hs : s < h.nsrc)
    (hw : MayWrite s h) (hjs : ∃ v, cur h σ s = .js v)
    (hst : C.raw x = true ∨ isStateProxy E (val h σ s) = true ∨
      (kindOf E h.objs (val h σ s) ≠ some .plain ∧ kindOf E h.objs (val h σ s) ≠ some .array)) :
    ∃ A0 σ', ReadActs s h A0 ∧ Evals E C n eq (.logic x op r) sl h σ (val h σ s) sl h (A0 ++ setActs E s (val h σ s) h σ) σ' ∧
      σ' = setTo E.O h σ s (.js (val h σ s)) ∧ cur h σ' s = .js (val h σ s) ∧
      ((∀ q, val h σ s = .prim q → E.O.strictEq q q = true) → σ' = σ) := by
  obtain ⟨A0, hrd, hA0⟩ := read_sets (E := E) (C := C) (n := n) (eq := eq) hx h σ
  obtain ⟨pv, h', σ', h3, h4⟩ := putVar_exec (C := C) hEq hx hs hw σ (val h σ s)
  obtain ⟨h5, h6⟩ := h4.spec.same hst
  subst h5; subst h6
  have hcur : cur h' σ s = .js (val h' σ s) := by
    obtain ⟨v, hv⟩ := hjs; unfold val; rw [hv]; rfl
  refine ⟨A0, σ', hA0, by
    have hrd' : (readVar x sl h').exec eq σ = _ := hrd
    show (X.bind (readVar x) (fun a =>
      if op.takes C.js a then X.bind (evalF E C (callN E C n) r) (fun v => putVar E C.raw x v) else putVar E C.raw x a) sl h').exec eq σ = _
    rw [X.exec_ok hrd']
    simp only [ht, Bool.false_eq_true, ite_false]
    rw [h3]
    rfl
    , h4.sources, ?_, fun hr => ?_⟩
  · rw [h4.value hs, hcur]; simp
  · rw [h4.sources]; unfold setTo; rw [hcur]
    have : svEq E.O (.js (val h' σ s)) (.js (val h' σ s)) = true := by
      cases hv : val h' σ s with
      | prim q => simpa [svEq, xjEq] using hr q hv
      | _ => simp [svEq, xjEq]
    simp [this]

/-- **CheckMutation when a logical assignment short-circuits** (req state.decl.logical-assignment, last
  sentence). In the function of a derived, for a variable that the derived did not create, and whatever
  the right operand is, `v op= right` throws `state_unsafe_mutation` although it would store the current
  value; no source changes. -/
theorem logic_short_derived {x : Nm} {op : LOp} (r : Ex P) {sl : Slots} {s : Nat} {h : H P} {σ : Nat → SV P}
    (hx : sl.at x = some s) (ht : op.takes C.js (val h σ s) = false) :
    ∃ h' A', (eval E C n (.derived (.logic x op r)) sl h).exec eq σ =
      ((.err (.rt "state_unsafe_mutation") h', sl), A', σ) ∧ h'.objs = h.objs ∧ h'.prx = h.prx := by
  have hv : val (startRun .derived h) σ s = val h σ s := rfl
  obtain ⟨A0, hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx (startRun .derived h) σ
  have hw : checkMutation s (startRun .derived h) = .ret (.err (.rt "state_unsafe_mutation") (startRun .derived h)) := by
    simp [checkMutation, startRun]
  have hp := putVar_unsafe (C := C) (E := E) hx hw (val h σ s)
  have : (evalF E C (callN E C n) (.logic x op r) sl (startRun .derived h)).exec eq σ =
      ((.err (.rt "state_unsafe_mutation") (startRun .derived h), sl), A0, σ) := by
    have hrd' : (readVar x sl (startRun .derived h)).exec eq σ = _ := hrd
    show (X.bind (readVar x) (fun a =>
      if op.takes C.js a then X.bind (evalF E C (callN E C n) r) (fun v => putVar E C.raw x v) else putVar E C.raw x a) sl (startRun .derived h)).exec eq σ = _
    rw [X.exec_ok hrd']
    simp only [hv, ht, Bool.false_eq_true, ite_false]
    rw [hp]; simp [Prg.exec]
  refine ⟨{ startRun .derived h with rx := h.rx, untrack := h.untrack, owned := h.owned }, A0, ?_, rfl, rfl⟩
  unfold eval evalF
  simp only
  rw [Prg.exec_bind, this]
  simp [Prg.exec, onMem]

/-! ### Raw state variables -/

/-- **A raw state variable stores the value itself** (req state.raw.no-proxy, req state.decl.write). For
  every right operand, an assignment to a raw variable creates no state proxy (the memory is the one
  that the right operand left), its value is `w`, and a read of the variable then gives `w`; when `w` is
  a primitive that StrictEquals finds equal to the current one, the source keeps the current one (`-0`
  after `+0`, state.equality.strict). -/
theorem raw_write (hEq : Strict E eq) {x : Nm} (hraw : C.raw x = true) {r : Ex P} {sl sl1 : Slots} {h h1 : H P}
    {σ σ1 : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) {s : Nat}
    (hx : sl1.at x = some s) (hs : s < h1.nsrc) (hw : MayWrite s h1) :
    ∃ σ' A', Evals E C n eq (.asg x r) sl h σ w sl1 h1 A' σ' ∧
      ∃ v A'', Evals E C n eq (.read x) sl1 h1 σ' v sl1 h1 A'' σ' ∧
        ((∀ p, w ≠ .prim p) → v = w) ∧ (v = w ∨ (svEq E.O (.js w) (cur h1 σ1 s) = true ∧ v = val h1 σ1 s)) := by
  obtain ⟨pv, h', σ', h2, h3⟩ := assign_exec hEq hr hx hs hw
  obtain ⟨rfl, rfl⟩ := h3.spec.same (.inl hraw)
  obtain ⟨A'', hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx h' σ'
  refine ⟨σ', _, h2, _, A'', hrd, h3.value_obj hs, ?_⟩
  unfold val
  rw [h3.value hs]
  split
  · exact .inl rfl
  · rename_i hc; exact .inr ⟨by simpa using hc, rfl⟩

/-- **The declaration of a raw state variable** (req state.raw.no-proxy): no state proxy is created, and a
  read gives exactly the initial argument. -/
theorem raw_decl {x : Nm} (hraw : C.raw x = true) {r : Ex P} {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P}
    {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) (hf : Fresh h1 σ1) :
    ∃ s h' A', Evals E C n eq (.seq (.decl x r) (.read x)) sl h σ w (sl1.put x s) h' A' σ1 ∧
      h'.prx = h1.prx ∧ h'.objs = h1.objs := by
  obtain ⟨pv, h2, h', _, hc, hi, hh, hv, _⟩ := initVar_exec (C := C) (E := E) (x := x) sl1 hf w
  obtain ⟨rfl, rfl⟩ := hc.same (.inl hraw)
  have hx : (sl1.put x h2.nsrc).at x = some h2.nsrc := by cases x <;> simp [Slots.put, Slots.at]
  obtain ⟨A', hrd, _⟩ := read_exec (E := E) (C := C) (n := n) (eq := eq) hx h' σ1
  have hval : val h' σ1 h2.nsrc = pv := by unfold val; rw [hv]; rfl
  rw [hval] at hrd
  refine ⟨h2.nsrc, h', A ++ A', ?_, by rw [hh], by rw [hh]⟩
  have hd : Evals E C n eq (.decl x r) sl h σ .undef (sl1.put x h2.nsrc) h' A σ1 := by
    show (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (initVar E C.raw x v) (fun _ => X.pure XJ.undef)) sl h).exec eq σ = _
    rw [hr.then]
    simp [X.bind, hi, Prg.exec, X.pure]
  have hrd' : (evalF E C (callN E C n) (.read x) (sl1.put x h2.nsrc) h').exec eq σ1 = _ := hrd
  show (X.bind (evalF E C (callN E C n) (.decl x r)) (fun _ => evalF E C (callN E C n) (.read x)) sl h).exec eq σ = _
  rw [hd.then, hrd']

end SvelteReactivity.Pkg04State05
