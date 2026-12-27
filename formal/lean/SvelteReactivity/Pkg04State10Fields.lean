/-
  Annex D.1, package 04-state-10: the requirements on state fields as statements about every program.

  `Runs … fr e h σ v h' A σ'` says that the evaluation of `e` in the frame `fr`, from the memory `h` and the
  values `σ` of the sources, completes with `v`; `A` lists its reads and writes of sources. The operands of
  every theorem are arbitrary expressions, described by such a run.

  * `FieldAt C h a r d`: `o.r`, for `o` the instance `a`, is the state field `d`.
  * req state.field.accessor: `field_is_accessor`, `enumeration`, `in_and_own`.
  * req state.field.proxy: `field_declaration`, `field_assignment_stores`.
  * req state.field.logical-assignment: `logic_short`, `logic_short_derived`, `logic_takes`, `logic_takes_is_assignment`, `assign_derived_throws`.
  * req state.field.assignment-value: `assign_exec`, `assignment_value`.
  * req state.field.private-receiver: `private_receiver`, `update_exec`, `public_private_distinct`.
  * req state.field.per-instance: `field_write_elsewhere`.
  * req state.field.subclass: `construct_fields`, `new_fields`, `inherited_accessor`, `Good.fieldAt`.
  * req state.field.this-binding: `method_this`, `detached_this`, `arrow_this`, `arrow_field_this`.

  Clause references: sec-state-fields-runtime-client, sec-state-runtime-client, sec-checkmutation, sec-get,
  sec-set, sec-createstateproxy.
-/
import SvelteReactivity.Pkg04State10State
import SvelteReactivity.Pkg04State06Reads

namespace SvelteReactivity.Pkg04State10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (bind_ok bind_err bind_ok_err getVar_run isTracked)

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {E : Env P} {C : Prog P} {eq : Nat → SV P → SV P → Bool}

/-- The evaluation of `e` completes with `v`; `A` lists its reads and writes of sources. -/
def Runs (E : Env P) (C : Prog P) (eq : Nat → SV P → SV P → Bool) (n : Nat) (fr : Frame P) (e : Ex P) (h : H P) (σ : Nat → SV P)
    (v : XJ P) (h' : H P) (A : List (Prg.Act (SV P))) (σ' : Nat → SV P) : Prop :=
  (eval E C n fr e h).exec eq σ = (.ok v h', A, σ')

/-- The state before a step: the memory is fresh and the invariant holds. Every program keeps it (`Runs.good`), and
  it holds in every state of the machine that programs reach (`Pkg04State10Machine.lean`). -/
structure Good (C : Prog P) (h : H P) (σ : Nat → SV P) : Prop where
  fresh : Fresh h σ
  inv : Inv C h

section basic
variable {n : Nat} {fr : Frame P} {e : Ex P} {h h' : H P} {σ σ' : Nat → SV P} {v : XJ P} {A : List (Prg.Act (SV P))}

theorem Runs.good (L : EnvObj E) (hC : C.Ordered) (hr : Runs E C eq n fr e h σ v h' A σ') (hg : Good C h σ) :
    Good C h' σ' ∧ Grow h h' := by
  have := eval_safe L hC n fr e h eq σ hg.fresh hg.inv
  rw [show (eval E C n fr e h).exec eq σ = _ from hr] at this
  exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

end basic

/-! ### References to state fields -/

/-- What designates a state field of the instance `a`: `.k` where the instance has no own property `k` and the first
  prototype on its chain that has `k` has the accessor of `d`, or `.#x` in a class whose private state field `x` is `d`. -/
def FieldAt (C : Prog P) (h : H P) (a : Nat) : Acc → Nat → Prop
  | .pub k, d => ∃ c els, instAt h a = some (c, els) ∧ propOf els k.pk = none ∧ C.look c k = some (.acc d)
  | .priv c x, d => C.decl c true x = some d

/-- A reference to a state field stays one, whatever the program does. -/
theorem FieldAt.grow (hN : C.NoHide) {h h' : H P} {a d : Nat} {r : Acc} (hf : FieldAt C h a r d) (hg : Grow h h') (hi : Inv C h') :
    FieldAt C h' a r d := by
  cases r with
  | pub k =>
    obtain ⟨c, els, h1, _, h3⟩ := hf
    obtain ⟨els', h4⟩ := hg.inst a c els h1
    refine ⟨c, els', h4, ?_, h3⟩
    cases h5 : propOf els' k.pk with
    | none => rfl
    | some v => exact absurd h3 (hi.own hN a c els' k v d h4 h5)
  | priv c x => exact hf

/-- In every state that a program reaches, a name whose lookup finds the accessor of `d` designates the state field, on the
  instances of the class that declares it and of its subclasses (`inherited_accessor`). -/
theorem Good.fieldAt (hN : C.NoHide) {h : H P} {σ : Nat → SV P} (hg : Good C h σ) {a c d : Nat} {els : List (PKey × XJ P)} {k : Key}
    (hi : instAt h a = some (c, els)) (hl : C.look c k = some (.acc d)) : FieldAt C h a (.pub k) d :=
  ⟨c, els, hi, by
    cases h5 : propOf els k.pk with
    | none => rfl
    | some v => exact absurd hl (hg.inv.own hN a c els k v d hi h5), hl⟩

theorem getRef_field {h : H P} {a d : Nat} {r : Acc} (hf : FieldAt C h a r d) : getRef E C (.ext a) r h = getField a d h := by
  cases r with
  | pub k =>
    obtain ⟨c, els, h1, h2, h3⟩ := hf
    simp only [getRef, getPub, h1, h2, h3]
  | priv c x =>
    have hf : C.decl c true x = some d := hf
    simp only [getRef, hf]

/-- Whether the name is private. -/
def Acc.isPriv : Acc → Bool
  | .pub _ => false
  | .priv _ _ => true

theorem setRef_field {h : H P} {a d : Nat} {r : Acc} (hf : FieldAt C h a r d) (w : XJ P) :
    setRef E C (.ext a) r w h = M.bind (setField E C a d w) (fun pv => M.pure (if r.isPriv then pv else w)) h := by
  cases r with
  | pub k =>
    obtain ⟨c, els, h1, h2, h3⟩ := hf
    simp only [setRef, M.bind, setPub, h1, h2, h3, Acc.isPriv]
    generalize setField E C a d w h = p
    induction p with
    | ret r => cases r <;> rfl
    | get s k ih => exact congrArg (Prg.get s) (funext ih)
    | peek s k ih => exact congrArg (Prg.peek s) (funext ih)
    | set s v k ih => exact congrArg (Prg.set s v) ih
  | priv c x =>
    have hf : C.decl c true x = some d := hf
    simp only [setRef, hf, Acc.isPriv, ite_true, M.bind]
    generalize setField E C a d w h = p
    induction p with
    | ret r => cases r <;> rfl
    | get s k ih => exact congrArg (Prg.get s) (funext ih)
    | peek s k ih => exact congrArg (Prg.peek s) (funext ih)
    | set s v k ih => exact congrArg (Prg.set s v) ih

/-- The read of a state field of the instance `a` is one read of its source. -/
theorem getField_exec {h : H P} {a d s : Nat} (hs : slotOf h a d = some s) (σ : Nat → SV P) :
    ∃ A, (getField a d h).exec eq σ = (.ok (val h σ s) h, A, σ) ∧ ReadActs s h A := by
  unfold getField; rw [hs]
  by_cases hq : h.untrack = true ∨ s ∈ h.owned
  · refine ⟨[.peek s], ?_, rfl, fun h1 h2 => ?_⟩
    · simp [getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]
    · rcases hq with hq | hq
      · rw [h1] at hq; cases hq
      · exact absurd hq h2
  · refine ⟨[.get s], ?_, rfl, fun _ _ => rfl⟩
    simp [getVar, M.bind, M.getS, hq, Prg.bind, Prg.exec, M.pure, val, cur, bind, pure]

/-- The assignment of a state field where CheckMutation passes: Set of the source of the instance. -/
theorem setRef_exec (hEq : Strict E eq) {h : H P} {a d s : Nat} {r : Acc} (hf : FieldAt C h a r d) (hs : slotOf h a d = some s)
    (hi : Inv C h) (hw : MayWrite s h) (σ : Nat → SV P) (w : XJ P) :
    ∃ pv h' σ', (setRef E C (.ext a) r w h).exec eq σ = (.ok (if r.isPriv then pv else w) h', setActs E s pv h σ, σ') ∧
      Stores E (C.rawOf d) s w h σ pv h' σ' := by
  obtain ⟨pv, h', h1, h2, h3⟩ := setVarX_exec E eq σ (C.rawOf d) w (hi.lt a d s hs) hw (hEq s)
  refine ⟨pv, h', _, ?_, h1, h2, rfl⟩
  rw [setRef_field hf]
  have h4 : (setField E C a d w h).exec eq σ = (.ok pv h', setActs E s pv h σ, setTo E.O h σ s (.js pv)) := by
    unfold setField; rw [hs]; exact h3
  rw [bind_ok h4]; simp [M.pure, Prg.exec]

/-- Where CheckMutation fails, the assignment throws and changes nothing. -/
theorem setRef_unsafe {h : H P} {a d s : Nat} {r : Acc} (hf : FieldAt C h a r d) (hs : slotOf h a d = some s)
    (hw : checkMutation s h = .ret (.err (.rt "state_unsafe_mutation") h)) (w : XJ P) :
    setRef E C (.ext a) r w h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  rw [setRef_field hf]
  unfold M.bind setField; rw [hs]
  simp only
  rw [setVarX_unsafe E _ _ hw]; rfl

/-! ### Reads and assignments -/

section expressions
variable {n : Nat} {fr : Frame P} {o e : Ex P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {a d s : Nat} {r : Acc} {w : XJ P}
  {A1 A2 : List (Prg.Act (SV P))}

/-- **A read of a state field** (req state.field.reactive, req state.field.private-receiver): `o.x` and `o.#x` are Get of the source that the
  instance `o` has for the field, and give its current value. -/
theorem read_exec (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s) :
    ∃ A, Runs E C eq n fr (.get o r) h σ (val h1 σ1 s) h1 (A1 ++ A) σ1 ∧ ReadActs s h1 A := by
  obtain ⟨A, h3, h4⟩ := getField_exec (eq := eq) hs σ1
  refine ⟨A, ?_, h4⟩
  refine (bind_ok ho).trans ?_
  rw [getRef_field hf, h3]

/-- **An assignment to a state field** (req state.field.assignment-value, req state.field.proxy, req state.field.reactive). For any object
  expression that evaluates to the instance `a` and any right operand that evaluates to `w`, `o.x = e` performs, after
  them, CheckMutation and one Set of the source of `a`, with CreateStateProxy(w) for `$state` and `w` for `$state.raw`
  (`Stores`), and nothing else. Its value is the value given to Set for a private field, and `w` for a public one. -/
theorem assign_exec (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) (hg : Good C h1 σ1)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s)
    (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) (hw : MayWrite s h2) :
    ∃ pv h' σ', Runs E C eq n fr (.set o r e) h σ (if r.isPriv then pv else w) h' (A1 ++ (A2 ++ setActs E s pv h2 σ2)) σ' ∧
      Stores E (C.rawOf d) s w h2 σ2 pv h' σ' := by
  obtain ⟨g2, gr⟩ := he.good L hN.ordered hg
  obtain ⟨pv, h', σ', h3, h4⟩ := setRef_exec hEq (hf.grow hN gr g2.inv) (gr.slot a d s hs) g2.inv hw σ2 w
  refine ⟨pv, h', σ', ?_, h4⟩
  refine (bind_ok ho).trans ?_
  have he' : (evalF E C (run E C n) fr e h1).exec eq σ1 = _ := he
  rw [bind_ok he', h3]

/-- **The value of an assignment to a state field** (req state.field.assignment-value). For a public field it is the right operand
  `w`. For a private field it is the value `pv` that the source holds afterwards (for a primitive, one that is strictly
  equal to it); for a `$state` field and a plain object or array `w` it is a state proxy of `w`, not `w`. The value of
  the public field afterwards is that proxy too, so the expression and the field differ. -/
theorem assignment_value (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) (hg : Good C h1 σ1)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s)
    (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) (hw : MayWrite s h2) :
    ∃ v h' A σ', Runs E C eq n fr (.set o r e) h σ v h' A σ' ∧ slotOf h' a d = some s ∧
      (r.isPriv = false → v = w) ∧
      (r.isPriv = true → (cur h' σ' s = .js v ∨ svEq E.O (.js v) (cur h' σ' s) = true)) ∧
      (C.rawOf d = false → isStateProxy E w = false → (kindOf E h2.objs w = some .plain ∨ kindOf E h2.objs w = some .array) →
        ∃ i q, val h' σ' s = .prx i ∧ prxAt h' i = some q ∧ q.target = w ∧ val h' σ' s ≠ w ∧ (r.isPriv = true → v = .prx i)) := by
  obtain ⟨g2, gr⟩ := he.good L hN.ordered hg
  obtain ⟨pv, h', σ', h3, h4⟩ := assign_exec L hN hEq hg ho hf hs he hw
  have hlt := g2.inv.lt a d s (gr.slot a d s hs)
  refine ⟨_, h', _, σ', h3, ?_, fun hp => by simp [hp], fun hp => ?_, fun hr h5 h6 => ?_⟩
  · rw [slotOf_congr h4.spec.objs]; exact gr.slot a d s hs
  · simp only [hp, ite_true]
    rw [h4.value hlt]
    split
    · exact .inl rfl
    · rename_i hc; exact .inr (by simpa using hc)
  · rw [hr] at h4
    obtain ⟨i, q, rfl, h7, h8, _⟩ := (write_state h4).1 h5 h6
    have h9 := h4.value_obj hlt (fun p => by simp)
    refine ⟨i, q, h9, h7, h8, fun he => ?_, fun hp => by simp [hp]⟩
    rw [← he, h9] at h5; cases h5

/-- **What an assignment stores in a state field** (req state.field.proxy). In a `$state` field, for a plain object or an array `w`, it is a
  state proxy whose target is `w`; every other value, and every value in a `$state.raw` field, is stored as it is (for
  a primitive that is strictly equal to the current value, the field keeps that one). A later read of the field
  gives the stored value. -/
theorem field_assignment_stores (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) (hg : Good C h1 σ1)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s)
    (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) (hw : MayWrite s h2) :
    ∃ v h' A σ' pv, Runs E C eq n fr (.set o r e) h σ v h' A σ' ∧ slotOf h' a d = some s ∧
      (C.rawOf d = false → isStateProxy E w = false → (kindOf E h2.objs w = some .plain ∨ kindOf E h2.objs w = some .array) →
        ∃ i q, pv = .prx i ∧ prxAt h' i = some q ∧ q.target = w ∧ prxAt h2 i = none) ∧
      ((C.rawOf d = true ∨ isStateProxy E w = true ∨ (kindOf E h2.objs w ≠ some .plain ∧ kindOf E h2.objs w ≠ some .array)) → pv = w) ∧
      ((∀ p, pv ≠ .prim p) → val h' σ' s = pv) ∧
      (val h' σ' s = pv ∨ (svEq E.O (.js pv) (cur h2 σ2 s) = true ∧ val h' σ' s = val h2 σ2 s)) := by
  obtain ⟨g2, gr⟩ := he.good L hN.ordered hg
  obtain ⟨pv, h', σ', h3, h4⟩ := assign_exec L hN hEq hg ho hf hs he hw
  have hlt := g2.inv.lt a d s (gr.slot a d s hs)
  refine ⟨_, h', _, σ', pv, h3, ?_, fun hr h5 h6 => ?_, fun h5 => (h4.spec.same h5).1, h4.value_obj hlt, ?_⟩
  · rw [slotOf_congr h4.spec.objs]; exact gr.slot a d s hs
  · rw [hr] at h4; exact (write_state h4).1 h5 h6
  · unfold val; rw [h4.value hlt]
    split
    · exact .inl rfl
    · rename_i hc; exact .inr ⟨by simpa using hc, rfl⟩

/-- **`o.x++`, `o.x--` and the prefix forms** (req state.field.private-receiver): one read of the source of the instance, and one Set of the same source with the new numeric value;
  the value is the old numeric value for the postfix forms and the new one for the prefix forms. -/
theorem update_exec (hEq : Strict E eq) (hg : Good C h1 σ1) (inc pre : Bool)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s) (hw : MayWrite s h1) :
    ∃ A pv h' σ', ReadActs s h1 A ∧
      Runs E C eq n fr (.upd o r inc pre) h σ
        (if pre then (if r.isPriv then pv else C.js.step inc (C.js.numeric (val h1 σ1 s))) else C.js.numeric (val h1 σ1 s))
        h' (A1 ++ (A ++ setActs E s pv h1 σ1)) σ' ∧
      Stores E (C.rawOf d) s (C.js.step inc (C.js.numeric (val h1 σ1 s))) h1 σ1 pv h' σ' := by
  obtain ⟨A, h3, h4⟩ := getField_exec (eq := eq) hs σ1
  obtain ⟨pv, h', σ', h5, h6⟩ := setRef_exec hEq hf hs hg.inv hw σ1 (C.js.step inc (C.js.numeric (val h1 σ1 s)))
  refine ⟨A, pv, h', σ', h4, ?_, h6⟩
  refine (bind_ok ho).trans ?_
  rw [bind_ok (by rw [getRef_field hf]; exact h3), bind_ok h5]
  simp [M.pure, Prg.exec]

/-! ### Logical assignment -/

/-- **A logical assignment that short-circuits** (req state.field.logical-assignment): `&&=` when the current value is falsy, `||=` when it
  is truthy, `??=` when it is not nullish. For every right operand, about which nothing is assumed (it may throw), the run is the evaluation of the object and one read of the field; no Set, not even a look at the source by Set, is performed, no
  source and no object changes, and CheckMutation is not performed: nothing is assumed about the running reaction. The
  value is the current value. -/
theorem logic_short (e : Ex P) {op : LOp} (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d)
    (hs : slotOf h1 a d = some s) (ht : op.takes C.js.js (val h1 σ1 s) = false) :
    ∃ A, Runs E C eq n fr (.logic o r op e) h σ (val h1 σ1 s) h1 (A1 ++ A) σ1 ∧ ReadActs s h1 A ∧
      Runs E C eq n fr (.get o r) h σ (val h1 σ1 s) h1 (A1 ++ A) σ1 := by
  obtain ⟨A, h3, h4⟩ := getField_exec (eq := eq) hs σ1
  refine ⟨A, ?_, h4, ?_⟩
  · refine (bind_ok ho).trans ?_
    rw [bind_ok (by rw [getRef_field hf]; exact h3)]
    simp [ht, M.pure, Prg.exec]
  · refine (bind_ok ho).trans ?_
    rw [getRef_field hf, h3]

/-- **A logical assignment that evaluates its right operand** (req state.field.logical-assignment, req state.field.assignment-value): the field is read,
  the operand is evaluated, and then the field is assigned as by `=`, with CheckMutation and one Set; the value is that of
  the assignment. -/
theorem logic_takes (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) (hg : Good C h1 σ1) {op : LOp}
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s)
    (ht : op.takes C.js.js (val h1 σ1 s) = true) (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) (hw : MayWrite s h2) :
    ∃ A pv h' σ', ReadActs s h1 A ∧
      Runs E C eq n fr (.logic o r op e) h σ (if r.isPriv then pv else w) h' (A1 ++ (A ++ (A2 ++ setActs E s pv h2 σ2))) σ' ∧
      Stores E (C.rawOf d) s w h2 σ2 pv h' σ' := by
  obtain ⟨g2, gr⟩ := he.good L hN.ordered hg
  obtain ⟨A, h3, h4⟩ := getField_exec (eq := eq) hs σ1
  obtain ⟨pv, h', σ', h5, h6⟩ := setRef_exec hEq (hf.grow hN gr g2.inv) (gr.slot a d s hs) g2.inv hw σ2 w
  refine ⟨A, pv, h', σ', h4, ?_, h6⟩
  refine (bind_ok ho).trans ?_
  rw [bind_ok (by rw [getRef_field hf]; exact h3)]
  have he' : (evalF E C (run E C n) fr e h1).exec eq σ1 = _ := he
  simp only [ht, ite_true]
  rw [bind_ok he', h5]

/-- **It is the assignment with `=`** (req state.field.logical-assignment): however the right operand and the assignment end, a logical
  assignment that does not short-circuit has the result, the exception, the memory and the values of the sources of `o.x = e`; it performs one more read. -/
theorem logic_takes_is_assignment (e : Ex P) {op : LOp} (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d)
    (hs : slotOf h1 a d = some s) (ht : op.takes C.js.js (val h1 σ1 s) = true) :
    ((eval E C n fr (.logic o r op e) h).exec eq σ).1 = ((eval E C n fr (.set o r e) h).exec eq σ).1 ∧
      ((eval E C n fr (.logic o r op e) h).exec eq σ).2.2 = ((eval E C n fr (.set o r e) h).exec eq σ).2.2 := by
  obtain ⟨A, h3, _⟩ := getField_exec (eq := eq) hs σ1
  have h4 : (eval E C n fr (.logic o r op e) h).exec eq σ = _ := bind_ok ho
  have h5 : (eval E C n fr (.set o r e) h).exec eq σ = _ := bind_ok ho
  rw [h4, h5, bind_ok (by rw [getRef_field hf]; exact h3)]
  simp only [ht, ite_true, and_self]

/-- **In a derived, a logical assignment that short-circuits does not throw** (req state.field.logical-assignment): the evaluation
  completes with the current value of the field, whatever the right operand is. -/
theorem logic_short_derived (e : Ex P) {op : LOp} (ho : Runs E C eq n fr o (startRun .derived h) σ (.ext a) h1 A1 σ1)
    (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s) (ht : op.takes C.js.js (val h1 σ1 s) = false) :
    ∃ A h', Runs E C eq n fr (.derived (.logic o r op e)) h σ (val h1 σ1 s) h' (A1 ++ A) σ1 ∧ setsOf A = [] := by
  obtain ⟨A, h3, h4, _⟩ := logic_short e ho hf hs ht
  refine ⟨A, { h1 with rx := h.rx, untrack := h.untrack, owned := h.owned }, ?_, h4.1⟩
  show ((evalF E C (run E C n) fr (.logic o r op e) (startRun .derived h)).bind _).exec eq σ = _
  have h3' : (evalF E C (run E C n) fr (.logic o r op e) (startRun .derived h)).exec eq σ = _ := h3
  rw [Prg.exec_bind, h3']
  simp [Prg.exec, onMem]

/-- **In a derived that did not create the instance, an assignment that is performed throws** (sec-checkmutation), with `=` and
  with a logical assignment that does not short-circuit; so the short-circuit of `logic_short_derived` is what makes
  the difference. No source changes in the assignment. -/
theorem assign_derived_throws (L : EnvObj E) (hN : C.NoHide) (hg : Good C h σ) (hs0 : slotOf h a d = some s)
    (ho : Runs E C eq n fr o (startRun .derived h) σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d)
    (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) :
    ∃ h', (eval E C n fr (.derived (.set o r e)) h).exec eq σ = (.err (.rt "state_unsafe_mutation") h', A1 ++ A2, σ2) := by
  have g0 : Good C (startRun .derived h) σ := ⟨hg.fresh.startRun _, hg.inv.congr rfl (Nat.le_refl _)⟩
  obtain ⟨g1, r1⟩ := ho.good L hN.ordered g0
  obtain ⟨g2, r2⟩ := he.good L hN.ordered g1
  have r3 := r1.trans r2
  have hs2 : slotOf h2 a d = some s := r3.slot a d s hs0
  have hlt : s < (startRun .derived h).nsrc := hg.inv.lt a d s hs0
  have hno : s ∉ h2.owned := fun hh => absurd (r3.owned s hlt hh) (by simp [startRun])
  have hw : checkMutation s h2 = .ret (.err (.rt "state_unsafe_mutation") h2) := by
    have e1 : h2.rx = some .derived := r3.rx
    have e2 : h2.untrack = false := r3.untrack
    simp [checkMutation, e1, e2, hno]
  have h5 := setRef_unsafe (E := E) (hf.grow hN r2 g2.inv) hs2 hw w
  refine ⟨{ h2 with rx := h.rx, untrack := h.untrack, owned := h.owned }, ?_⟩
  show ((evalF E C (run E C n) fr (.set o r e) (startRun .derived h)).bind _).exec eq σ = _
  have h6 : (evalF E C (run E C n) fr (.set o r e) (startRun .derived h)).exec eq σ =
      (.err (.rt "state_unsafe_mutation") h2, A1 ++ A2, σ2) := by
    refine (bind_ok ho).trans ?_
    have he' : (evalF E C (run E C n) fr e h1).exec eq σ1 = _ := he
    rw [bind_ok he', h5]; simp [Prg.exec]
  rw [Prg.exec_bind, h6]
  simp [Prg.exec, onMem]

/-! ### Receivers and instances -/

/-- **An assignment to a state field changes no other state field** (req state.field.per-instance, req state.field.private-receiver): neither
  another field of the instance, for example `count` for `#count`, nor any field of another instance. Their sources are
  others, and they have the values that they had when the right operand was evaluated. -/
theorem field_write_elsewhere (L : EnvObj E) (hN : C.NoHide) (hEq : Strict E eq) (hg : Good C h1 σ1)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hf : FieldAt C h1 a r d) (hs : slotOf h1 a d = some s)
    (he : Runs E C eq n fr e h1 σ1 w h2 A2 σ2) (hw : MayWrite s h2) :
    ∃ v h' A σ', Runs E C eq n fr (.set o r e) h σ v h' (A1 ++ (A2 ++ A)) σ' ∧ (∀ t x, Prg.Act.set t x ∈ A → t = s) ∧
      ∀ b d' s', slotOf h2 b d' = some s' → (b, d') ≠ (a, d) → s' ≠ s ∧ slotOf h' b d' = some s' ∧ val h' σ' s' = val h2 σ2 s' := by
  obtain ⟨g2, gr⟩ := he.good L hN.ordered hg
  obtain ⟨pv, h', σ', h3, h4⟩ := assign_exec L hN hEq hg ho hf hs he hw
  refine ⟨_, h', _, σ', h3, fun t x hx => ?_, fun b d' s' h5 h6 => ?_⟩
  · unfold setActs at hx
    split at hx
    · simp at hx; exact hx.1
    · simp at hx
  · have hne : s' ≠ s := fun hh => by
      subst hh
      obtain ⟨rfl, rfl⟩ := g2.inv.inj b d' a d s' h5 (gr.slot a d s' hs)
      exact h6 rfl
    refine ⟨hne, by rw [slotOf_congr h4.spec.objs]; exact h5, ?_⟩
    unfold val; rw [h4.others hne (g2.inv.lt b d' s' h5)]

/-- **A private name on another instance** (req state.field.private-receiver). In a method of the class `c` that runs with any `this`, let
  `o` evaluate to an instance `a` that has the private state field `x` of `c`. `o.#x++` reads and sets the source
  of `a`; every state field of `this`, when it is another instance, keeps its value. -/
theorem private_receiver (hEq : Strict E eq) (hg : Good C h1 σ1) (inc pre : Bool) {c : Nat} {x : Key} (hd : C.decl c true x = some d)
    (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1) (hs : slotOf h1 a d = some s) (hw : MayWrite s h1) :
    (∃ A, Runs E C eq n fr (.get o (.priv c x)) h σ (val h1 σ1 s) h1 (A1 ++ A) σ1 ∧ ReadActs s h1 A) ∧
    ∃ A pv v h' σ', ReadActs s h1 A ∧ Runs E C eq n fr (.upd o (.priv c x) inc pre) h σ v h' (A1 ++ (A ++ setActs E s pv h1 σ1)) σ' ∧
      Stores E (C.rawOf d) s (C.js.step inc (C.js.numeric (val h1 σ1 s))) h1 σ1 pv h' σ' ∧
      ∀ b d' s', fr.this = .ext b → b ≠ a → slotOf h1 b d' = some s' → s' ≠ s ∧ val h' σ' s' = val h1 σ1 s' := by
  refine ⟨read_exec ho (r := .priv c x) hd hs, ?_⟩
  obtain ⟨A, pv, h', σ', h3, h4, h5⟩ := update_exec (r := .priv c x) hEq hg inc pre ho hd hs hw
  refine ⟨A, pv, _, h', σ', h3, h4, h5, fun b d' s' _ hb h6 => ?_⟩
  have hne : s' ≠ s := fun hh => by subst hh; exact hb (hg.inv.inj b d' a d s' h6 hs).1
  exact ⟨hne, by unfold val; rw [h5.others hne (hg.inv.lt b d' s' h6)]⟩

/-- **`x` and `#x` are two fields** (req state.field.private-receiver, last sentence): a public and a private declaration of one class have
  different numbers, also when their names differ only by the `#`, and in every state that a program reaches the sources of the two in one instance are different. -/
theorem public_private_distinct (hi : Inv C h) {c c' : Nat} {x y : Key} {d d' : Nat} (h3 : C.decl c false x = some d) (h4 : C.decl c' true y = some d') :
    d ≠ d' ∧ ∀ s s', slotOf h a d = some s → slotOf h a d' = some s' → s ≠ s' := by
  have hne : d ≠ d' := by
    rintro rfl
    unfold Prog.decl at h3 h4
    rw [List.findIdx?_eq_some_iff_getElem] at h3 h4
    obtain ⟨hl, h5, _⟩ := h3
    obtain ⟨_, h6, _⟩ := h4
    simp only [decide_eq_true_eq] at h5 h6
    rw [h5.2.1] at h6; cases h6.2.1
  exact ⟨hne, fun s s' h5 h6 he => hne (hi.inj a d a d' s h5 (he ▸ h6)).2⟩

end expressions

/-! ### Accessors -/

section accessor

theorem mem_ownNames {l : List (PKey × XJ P)} {k : Key} : k ∈ ownNames l ↔ (propOf l k.pk).isSome = true := by
  induction l with
  | nil => simp [ownNames, propOf]
  | cons q l ih =>
    obtain ⟨k', v⟩ := q
    cases k' <;> cases k <;> simp only [ownNames, propOf, Key.pk, List.mem_cons, reduceCtorEq, ite_false, Key.str.injEq, Key.idx.injEq, PKey.str.injEq, PKey.idx.injEq, false_or] <;>
      (try exact ih)
    all_goals
      rename_i x y
      by_cases hx : x = y
      · subst hx; simp
      · simp only [hx, Ne.symm hx, ite_false, false_or]; exact ih

theorem ownPairs_names (l : List (PKey × XJ P)) : (ownPairs l).map (·.1) = ownNames l := by
  induction l with
  | nil => rfl
  | cons q l ih => obtain ⟨k', v⟩ := q; cases k' <;> simp [ownPairs, ownNames, ih]

/-- **A public state field is an accessor of the prototype of its class** (req state.field.accessor): the prototype object of `c` has the
  accessor of `d` under its name, whether the declaration is a class field or in the constructor; its getter called
  with an instance as the receiver is Get of the source of that instance. -/
theorem field_is_accessor {c : Nat} {k : Key} {d : Nat} (hd : C.decl c false k = some d) (n : Nat) (fr : Frame P) (h : H P) :
    C.protoOwn c k = some (.acc d) ∧ C.look c k = some (.acc d) ∧
      eval E C n fr (.proto c k) h = .ret (.ok (.prim (C.js.str "accessor")) h) := by
  have h1 : C.protoOwn c k = some (.acc d) := by unfold Prog.protoOwn; rw [hd]
  refine ⟨h1, ?_, by simp [eval, evalF, h1, M.pure]⟩
  unfold Prog.look Prog.anc Prog.chain
  simp [h1]

variable {n : Nat} {fr : Frame P} {o : Ex P} {h h1 : H P} {σ σ1 : Nat → SV P} {a c d : Nat} {k : Key} {A1 : List (Prg.Act (SV P))}
  {els : List (PKey × XJ P)}

/-- **`in` and `Object.hasOwn`** (req state.field.accessor). In every state that a program reaches (`Good`), for every instance whose
  prototype chain has the accessor of a state field under the name `k`, `k in o` is true and the instance has no own property `k`,
  whatever has been assigned to the field. Neither reads a source. -/
theorem in_and_own (hN : C.NoHide) (hg : Good C h1 σ1) (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1)
    (hi : instAt h1 a = some (c, els)) (hk : C.look c k = some (.acc d)) :
    Runs E C eq n fr (.inn k o) h σ (.prim (C.js.bool true)) h1 A1 σ1 ∧
      Runs E C eq n fr (.hasOwn o k) h σ (.prim (C.js.bool false)) h1 A1 σ1 := by
  have hown : propOf els k.pk = none := by
    cases h5 : propOf els k.pk with
    | none => rfl
    | some v => exact absurd hk (hg.inv.own hN a c els k v d hi h5)
  constructor
  · refine (bind_ok ho).trans ?_
    simp [withInst, hi, hown, hk, M.pure, Prg.exec]
  · refine (bind_ok ho).trans ?_
    simp [withInst, hi, hown, M.pure, Prg.exec]

/-- **`Object.keys` and `JSON.stringify`** (req state.field.accessor). `Object.keys(o)` is a new array of the names of the own properties
  of the instance, `JSON.stringify(o)` is the JSON text of these properties, and no state field that the instance
  has through its prototype chain is among them. -/
theorem enumeration (hN : C.NoHide) (hg : Good C h1 σ1) (ho : Runs E C eq n fr o h σ (.ext a) h1 A1 σ1)
    (hi : instAt h1 a = some (c, els)) :
    (∃ h', Runs E C eq n fr (.keys o) h σ (.ho h1.objs.length) h' A1 σ1 ∧
      h'.objs = h1.objs ++ [.ord true ((ownNames els).zipIdx.map (fun q => (.idx q.2, .prim (C.js.str q.1.name)))) (ownNames els).length]) ∧
    Runs E C eq n fr (.json o) h σ (.prim (C.js.json (ownPairs els))) h1 A1 σ1 ∧
    ∀ k d, C.look c k = some (.acc d) → k ∉ ownNames els ∧ ∀ v, (k, v) ∉ ownPairs els := by
  refine ⟨⟨{ h1 with objs := h1.objs ++ [.ord true ((ownNames els).zipIdx.map (fun q => (.idx q.2, .prim (C.js.str q.1.name)))) (ownNames els).length] },
    ?_, rfl⟩, ?_, fun k d hk => ?_⟩
  · refine (bind_ok ho).trans ?_
    simp [withInst, hi, allocObj, Prg.exec]
  · refine (bind_ok ho).trans ?_
    simp [withInst, hi, M.pure, Prg.exec]
  · have h1 : k ∉ ownNames els := fun hm => by
      rw [mem_ownNames, Option.isSome_iff_exists] at hm
      obtain ⟨v, hv⟩ := hm
      exact hg.inv.own hN a c els k v d hi hv hk
    exact ⟨h1, fun v hv => h1 (by rw [← ownPairs_names]; exact List.mem_map.mpr ⟨_, hv, rfl⟩)⟩

end accessor

/-! ### Declarations and construction -/

section construction
variable {n : Nat} {fr : Frame P} {e : Ex P} {h h1 h' : H P} {σ σ1 σ' : Nat → SV P} {c i d : Nat} {w : XJ P} {A : List (Prg.Act (SV P))}
  {els : List (PKey × XJ P)}

/-- **The declaration of a state field** (req state.field.proxy, req state.field.per-instance), `x = $state(e)` in the class body or
  `this.x = $state(e)` in the constructor. For every argument, evaluated to `w`, the instance gets a new source for the field,
  which no instance had. It holds `w` for `$state.raw` and for a value that CreateStateProxy returns as it is, and a new
  state proxy whose target is `w` for `$state` and a plain object or array. No source is read or written after `e`. -/
theorem field_declaration (he : Runs E C eq n fr e h σ w h1 A σ1) (hg : Good C h1 σ1) (hi : instAt h1 i = some (c, els))
    (hn : propOf els (slotKey d) = none) :
    ∃ pv s h', (execElem E C (evalF E C (run E C n) fr) i (.state d e) h).exec eq σ = (.ok () h', A, σ1) ∧
      slotOf h' i d = some s ∧ val h' σ1 s = pv ∧ (∀ b d', slotOf h1 b d' ≠ some s) ∧
      ((C.rawOf d = true ∨ isStateProxy E w = true ∨ (kindOf E h1.objs w ≠ some .plain ∧ kindOf E h1.objs w ≠ some .array)) → pv = w) ∧
      (C.rawOf d = false → isStateProxy E w = false → (kindOf E h1.objs w = some .plain ∨ kindOf E h1.objs w = some .array) →
        ∃ j q, pv = .prx j ∧ prxAt h' j = some q ∧ q.target = w) := by
  obtain ⟨pv, h2, h3, _, hc, hs, hh, hv, _⟩ := stateVar_run (E := E) (C.rawOf d) w hg.fresh
  have ho : h3.objs = h1.objs := by rw [hh]; exact hc.objs
  obtain ⟨h4, h5, h6, _, h7⟩ := addSlot_run (s := h2.nsrc) (a := i) (h := h3) (c := c) (els := els) (d := d) (by rw [instAt_congr ho]; exact hi) hn
  refine ⟨pv, h2.nsrc, h4, ?_, ?_, ?_, fun b d' hb => ?_, fun hq => (hc.same hq).1, fun a1 a2 a3 => ?_⟩
  · refine (bind_ok he).trans ?_
    unfold M.bind; rw [hs]
    show A ++ ((addSlot i d h2.nsrc h3).exec eq σ1).2.1 |> fun B => (((addSlot i d h2.nsrc h3).exec eq σ1).1, B, ((addSlot i d h2.nsrc h3).exec eq σ1).2.2) = _
    rw [h5]; simp [Prg.exec]
  · rw [slotOf_eq (instAt_iff.mpr ((h7 i).trans (ite_eq_left rfl))), propOf_append, hn]; simp [propOf]
  · have : cur h4 σ1 h2.nsrc = cur h3 σ1 h2.nsrc := by unfold cur M.resolve; rw [h6]
    unfold val; rw [this, hv]; rfl
  · have h8 := hg.inv.lt b d' _ hb
    have := hc.nsrc; omega
  · obtain ⟨b1, q, b2, b3⟩ := hc.proxied a1 a2 a3
    exact ⟨_, q, b1, by simp only [prxAt]; rw [h6, hh]; simp [b2], b3⟩

/-- An element whose execution completes. -/
theorem elems_fields (L : EnvObj E) (hC : C.Ordered) {c0 : Nat} (hown : ∀ (l : List (Elem P)), (∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor) →
      ∀ k e, .own k e ∈ l → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d)) (fr : Frame P) :
    ∀ (l : List (Elem P)) (h : H P) (σ : Nat → SV P) {h' : H P} {A : List (Prg.Act (SV P))} {σ' : Nat → SV P},
      (∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor) → Good C h σ → (∃ els, instAt h i = some (c0, els)) →
      (execElems E C (evalF E C (run E C n) fr) i l h).exec eq σ = (.ok () h', A, σ') →
      ∀ d e, .state d e ∈ l → ∃ s, slotOf h' i d = some s
  | [], _, _, _, _, _, _, _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | x :: l, h, σ, h', A, σ', hl, hg, hi, hr, d, e, hm => by
    have hev := evalF_safe L (run_safe L hC n) fr
    have h1 := safe_elem (E := E) hev i c0 x (fun k e he => hown (x :: l) hl k e (he ▸ List.mem_cons_self)) hi eq σ hg.fresh hg.inv
    unfold execElems M.bind at hr
    rw [Prg.exec_bind] at hr
    generalize hq : (execElem E C (evalF E C (run E C n) fr) i x h).exec eq σ = q at hr h1
    obtain ⟨r, A1, σ1⟩ := q
    cases r with
    | err y h2 => simp [Prg.exec] at hr
    | ok u h2 =>
      obtain ⟨g1, g2, g3⟩ := h1
      have hr' : (execElems E C (evalF E C (run E C n) fr) i l h2).exec eq σ1 = (.ok () h', ((execElems E C (evalF E C (run E C n) fr) i l h2).exec eq σ1).2.1, σ') := by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · exact congrArg (·.1) hr
        · exact congrArg (·.2.2) hr
      have hi' : ∃ els, instAt h2 i = some (c0, els) := by obtain ⟨els, hi⟩ := hi; exact g3.inst i c0 els hi
      have hl' : ∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.mp hm with rfl | hm
      · have h3 : ∃ s, slotOf h2 i d = some s := by
          have hq' : (M.bind (evalF E C (run E C n) fr e) (fun v => M.bind (stateVar E (C.rawOf d) v) (fun s => addSlot i d s)) h).exec eq σ =
            (.ok u h2, A1, σ1) := hq
          have h4 := hev e h eq σ hg.fresh hg.inv
          unfold M.bind at hq'
          rw [Prg.exec_bind] at hq'
          generalize hq2 : (evalF E C (run E C n) fr e h).exec eq σ = q2 at hq' h4
          obtain ⟨r2, A2, σ2⟩ := q2
          cases r2 with
          | err y h5 => simp [Prg.exec] at hq'
          | ok v h5 =>
            obtain ⟨pv, h6, h7, _, hc, hs, hh, _, _⟩ := stateVar_run (E := E) (C.rawOf d) v h4.1
            have hq3 := congrArg (·.1) hq'
            dsimp only at hq3
            rw [show stateVar E (C.rawOf d) v h5 = .ret (.ok h6.nsrc h7) from hs] at hq3
            simp only [Prg.bind] at hq3
            cases hi2 : instAt h7 i with
            | none =>
              have : addSlot i d h6.nsrc h7 = .ret (.err .typeError h7) := by unfold addSlot; rw [hi2]
              rw [this] at hq3; simp [Prg.exec] at hq3
            | some q4 =>
              obtain ⟨c4, els4⟩ := q4
              cases hp : propOf els4 (slotKey d) with
              | some v4 =>
                have : addSlot i d h6.nsrc h7 = .ret (.err .typeError h7) := by unfold addSlot; rw [hi2]; simp [hp]
                rw [this] at hq3; simp [Prg.exec] at hq3
              | none =>
                obtain ⟨h8, h9, _, _, h11⟩ := addSlot_run (s := h6.nsrc) hi2 hp
                rw [h9] at hq3
                simp only [Prg.exec, Res.ok.injEq] at hq3
                obtain ⟨_, rfl⟩ := hq3
                refine ⟨h6.nsrc, ?_⟩
                rw [slotOf_eq (instAt_iff.mpr ((h11 i).trans (ite_eq_left rfl))), propOf_append, hp]; simp [propOf]
        obtain ⟨s, h3⟩ := h3
        have h5 := safe_elems (E := E) hev i c0 l (hown l hl') hi' eq σ1 g1 g2
        rw [hr'] at h5
        exact ⟨s, h5.2.2.slot i d s h3⟩
      · exact elems_fields L hC hown fr l h2 σ1 hl' ⟨g1, g2⟩ hi' hr' d e hm

/-- What the class body and the constructor of `c` declare. -/
def Prog.Declares (C : Prog P) (c d : Nat) : Prop := ∃ e, .state d e ∈ (C.cls c).elems ++ (C.cls c).ctor

/-- **Construction creates the state fields of the class and of all its superclasses** (req state.field.subclass): when the part of `new` that
  the class `c` performs on the instance `i` completes, the instance has a source for every state field that the body
  or the constructor of `c`, or of a class above it, declares. The constructor part runs after the superclass and the
  field initializers. -/
theorem construct_fields (L : EnvObj E) (hC : C.Ordered) : ∀ (n c i c0 : Nat) (v : XJ P) (h : H P) (σ : Nat → SV P) {h' : H P} {w : XJ P}
    {A : List (Prg.Act (SV P))} {σ' : Nat → SV P}, Good C h σ → (∃ els, instAt h i = some (c0, els)) → c ∈ C.anc c0 →
    (run E C n (.init c i v) h).exec eq σ = (.ok w h', A, σ') → ∀ m b d, b ∈ C.chain m c → C.Declares b d → ∃ s, slotOf h' i d = some s
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _ => by simp [run, M.throw, Prg.exec] at hr
  | n + 1, c, i, c0, v, h, σ, h', w, A, σ', hg, hi, hc0, hr, m, b, d, hb, hd => by
    have hev : ∀ fr e, Safe C (evalF E C (run E C n) fr e) := evalF_safe L (run_safe L hC n)
    have hown : ∀ l : List (Elem P), (∀ x ∈ l, x ∈ (C.cls c).elems ++ (C.cls c).ctor) →
        ∀ k e, .own k e ∈ l → C.NoHide → ∀ d, C.look c0 k ≠ some (.acc d) :=
      fun l hl k e he hN => hN.own c0 c k e hc0 (hl _ he)
    -- one step of a sequence that completes
    have split : ∀ {α β : Type} {p : M P α} {f : α → M P β} {h : H P} {σ : Nat → SV P} {w : β} {A : List (Prg.Act (SV P))},
        (M.bind p f h).exec eq σ = (.ok w h', A, σ') → SafeAt C p h → Good C h σ → ∃ a h1 A1 A2 σ1, (p h).exec eq σ = (.ok a h1, A1, σ1) ∧
          Good C h1 σ1 ∧ Grow h h1 ∧ (f a h1).exec eq σ1 = (.ok w h', A2, σ') := by
      intro α β p f h σ w A hr hs hg
      have h1 := hs eq σ hg.fresh hg.inv
      unfold M.bind at hr
      rw [Prg.exec_bind] at hr
      generalize (p h).exec eq σ = q at hr h1
      obtain ⟨r, A1, σ1⟩ := q
      cases r with
      | err y h2 => simp [Prg.exec] at hr
      | ok a h2 =>
        refine ⟨a, h2, A1, _, σ1, rfl, ⟨h1.1, h1.2.1⟩, h1.2.2, Prod.ext (congrArg (·.1) hr) (Prod.ext rfl (congrArg (·.2.2) hr))⟩
    unfold run at hr
    obtain ⟨els, hi⟩ := hi
    -- the superclass
    have hsup : SafeAt C (match (C.cls c).base with
      | some b => M.bind (evalF E C (run E C n) ⟨.undef, v⟩ (C.cls c).superArg) (fun v =>
          M.bind (run E C n (.init b i v)) (fun _ => M.pure ()))
      | none => M.pure ()) h := by
      cases hb0 : (C.cls c).base with
      | none => exact .pure _ h
      | some b0 =>
        exact .bind (hev _ _ h) (fun v h1 g1 => .bind (run_safe L hC n (.init b0 i v) h1 (by
          obtain ⟨els', hi'⟩ := g1.inst i c0 els hi
          exact ⟨c0, els', hi', chain_base hC _ c0 c b0 (Nat.lt_succ_self _) hc0 hb0⟩)) (fun _ h _ => .pure _ h))
    obtain ⟨_, h1, A1, A2, σ1, r1, g1, w1, r2⟩ := split hr hsup hg
    obtain ⟨els1, hi1⟩ := w1.inst i c0 els hi
    have hS2 := safe_elems (E := E) (hev ⟨.ext i, .undef⟩) i c0 (C.cls c).elems (hown _ (fun x hx => List.mem_append_left _ hx)) ⟨els1, hi1⟩
    obtain ⟨_, h2, A3, A4, σ2, r3, g2, w2, r4⟩ := split r2 hS2 g1
    obtain ⟨els2, hi2⟩ := w2.inst i c0 els1 hi1
    have hS3 := safe_elems (E := E) (hev ⟨.ext i, v⟩) i c0 (C.cls c).ctor (hown _ (fun x hx => List.mem_append_right _ hx)) ⟨els2, hi2⟩
    obtain ⟨_, h3, A5, A6, σ3, r5, g3, w3, r6⟩ := split r4 hS3 g2
    have he : h3 = h' := by
      have := congrArg (·.1) r6
      simp [M.pure, Prg.exec] at this; exact this.2
    subst he
    cases m with
    | zero => cases hb
    | succ m =>
      unfold Prog.chain at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨e, he⟩ := hd
        rcases List.mem_append.mp he with he | he
        · obtain ⟨s, h5⟩ := elems_fields L hC hown _ _ h1 σ1 (fun x hx => List.mem_append_left _ hx) g1 ⟨els1, hi1⟩ r3 d e he
          exact ⟨s, w3.slot i d s h5⟩
        · exact elems_fields L hC hown _ _ h2 σ2 (fun x hx => List.mem_append_right _ hx) g2 ⟨els2, hi2⟩ r5 d e he
      · cases hb0 : (C.cls c).base with
        | none => rw [hb0] at hb; cases hb
        | some b0 =>
          rw [hb0] at hb r1
          have hS := hev ⟨.undef, v⟩ (C.cls c).superArg h eq σ hg.fresh hg.inv
          simp only [M.bind] at r1
          rw [Prg.exec_bind] at r1
          generalize (evalF E C (run E C n) ⟨.undef, v⟩ (C.cls c).superArg h).exec eq σ = q at r1 hS
          obtain ⟨r, B1, σ4⟩ := q
          cases r with
          | err y h5 => simp [Prg.exec] at r1
          | ok v' h5 =>
            obtain ⟨els5, hi5⟩ := hS.2.2.inst i c0 els hi
            dsimp only at r1
            rw [Prg.exec_bind] at r1
            generalize hq : (run E C n (.init b0 i v') h5).exec eq σ4 = q at r1
            obtain ⟨r, B2, σ5⟩ := q
            cases r with
            | err y h6 => simp [Prg.exec] at r1
            | ok v6 h6 =>
              have he : h6 = h1 := by
                have := congrArg (·.1) r1
                simp [M.pure, Prg.exec] at this; exact this
              subst he
              obtain ⟨s, h7⟩ := construct_fields L hC n b0 i c0 v' h5 σ4 ⟨hS.1, hS.2.1⟩ ⟨els5, hi5⟩
                (chain_base hC _ c0 c b0 (Nat.lt_succ_self _) hc0 hb0) hq m b d hb hd
              exact ⟨s, w3.slot i d s (w2.slot i d s h7)⟩

/-- **`new C(…)`** (req state.field.subclass, req state.field.per-instance): when it completes, its value is a new instance of `c`, which has a
  source for each state field that `c` or a class above it declares. The sources differ from each other and from the
  sources of every instance that existed, which keep theirs. -/
theorem new_fields (L : EnvObj E) (hC : C.Ordered) {ae : Ex P} (hg : Good C h σ) (hr : Runs E C eq (n + 1) fr (.new c ae) h σ w h' A σ') :
    ∃ i els, w = .ext i ∧ instAt h' i = some (c, els) ∧ h.objs.length ≤ i ∧
      (∀ b d, b ∈ C.anc c → C.Declares b d → ∃ s, slotOf h' i d = some s ∧
        (∀ d' s', slotOf h' i d' = some s' → d' ≠ d → s' ≠ s) ∧
        ∀ j d' s', slotOf h j d' = some s' → j ≠ i → s' ≠ s) ∧
      ∀ j d' s', slotOf h j d' = some s' → slotOf h' j d' = some s' := by
  obtain ⟨g', gr⟩ := hr.good L hC hg
  have h0 := evalF_safe L (run_safe L hC (n + 1)) fr ae h eq σ hg.fresh hg.inv
  have hr' : (M.bind (evalF E C (run E C (n + 1)) fr ae) (fun v => run E C (n + 1) (.new c v)) h).exec eq σ = _ := hr
  unfold M.bind at hr'
  rw [Prg.exec_bind] at hr'
  generalize (evalF E C (run E C (n + 1)) fr ae h).exec eq σ = q at hr' h0
  obtain ⟨r, A1, σ1⟩ := q
  cases r with
  | err y h1 => simp [Prg.exec] at hr'
  | ok v h1 =>
    dsimp only at hr'
    obtain ⟨f1, f2, f3⟩ := h0
    let h2 : H P := { h1 with objs := h1.objs ++ [(⟨.inst, c, []⟩ : Rec P).enc] }
    have e2 : allocRec (⟨.inst, c, []⟩ : Rec P) h1 = .ret (.ok h1.objs.length h2) := rfl
    have hi : instAt h2 h1.objs.length = some (c, []) := instAt_iff.mpr (by
      rw [recAt_push (h := h1) (h' := h2) rfl, ite_eq_left rfl, dec_enc])
    have g2 := SafeAt.allocRec (C := C) (r := (⟨.inst, c, []⟩ : Rec P)) (fun _ => rfl) h1 eq σ1 f1 f2
    rw [e2] at g2
    have e3 : run E C (n + 1) (.new c v) h1 = M.bind (run E C n (.init c h1.objs.length v)) (fun _ => M.pure (.ext h1.objs.length)) h2 := by
      simp only [run]; conv => lhs; unfold M.bind
      rw [e2]; rfl
    rw [e3] at hr'
    unfold M.bind at hr'
    rw [Prg.exec_bind] at hr'
    generalize hq : (run E C n (.init c h1.objs.length v) h2).exec eq σ1 = q at hr'
    obtain ⟨r, A2, σ2⟩ := q
    cases r with
    | err y h3 => simp [Prg.exec] at hr'
    | ok v3 h3 =>
      have h5 := congrArg (·.1) hr'
      simp only [M.pure, Prg.exec, Res.ok.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      have hrs := run_safe L hC n (.init c h1.objs.length v) h2 ⟨c, [], hi, anc_self c⟩ eq σ1 g2.1 g2.2.1
      rw [hq] at hrs
      obtain ⟨els, h6⟩ := hrs.2.2.inst _ c [] hi
      refine ⟨h1.objs.length, els, rfl, h6, ?_, fun b d hb hd => ?_, gr.slot⟩
      · exact f3.len
      · obtain ⟨s, h7⟩ := construct_fields L hC n c h1.objs.length c v h2 σ1 ⟨g2.1, g2.2.1⟩ ⟨[], hi⟩ (anc_self c) hq (c + 1) b d hb hd
        exact ⟨s, h7, fun d' s' h8 hne he => hne (g'.inv.inj _ d' _ d s (he ▸ h8) h7).2,
          fun j d' s' h8 hne he => hne (g'.inv.inj j d' _ d s (he ▸ gr.slot j d' s' h8) h7).1⟩

/-- **The accessors of a base class are found on the instances of a subclass** (req state.field.subclass): when `b` is on the prototype chain of
  `c` and no class before it on the chain has a member with the name `k`, `o.k` for an instance `o` of `c` is the state
  field of `b`. For a private state field no condition is needed: a method of `b` names it on every instance that has it
  (`FieldAt` for `.priv`). -/
theorem inherited_accessor {b : Nat} {k : Key} {l1 l2 : List Nat} (hd : C.decl b false k = some d) (hl : C.anc c = l1 ++ b :: l2)
    (hn : ∀ x ∈ l1, C.protoOwn x k = none) : C.look c k = some (.acc d) := by
  unfold Prog.look
  rw [hl, List.findSome?_append, List.findSome?_eq_none_iff.mpr hn]
  simp [Prog.protoOwn, hd]

end construction

/-! ### `this` -/

section this
variable {n : Nat} {fr : Frame P} {o x f t : Ex P} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P} {a c m : Nat} {k : Key} {u v : XJ P} {me : Meth}
  {A1 A2 A3 : List (Prg.Act (SV P))} {els : List (PKey × XJ P)}

/-- **A method called on the instance** (req state.field.this-binding): the body of the method that the prototype chain has under `k` is
  evaluated with `this` = the instance and the argument. -/
theorem method_this (L : EnvObj E) (hC : C.Ordered) (hg : Good C h1 σ1) (ho : Runs E C eq (n + 1) fr o h σ (.ext a) h1 A1 σ1)
    (hi : instAt h1 a = some (c, els)) (hk : propOf els k.pk = none) (hl : C.look c k = some (.meth m)) (hm : C.meths[m]? = some me)
    (hx : Runs E C eq (n + 1) fr x h1 σ1 v h2 A2 σ2) :
    (eval E C (n + 1) fr (.callM o k x) h).exec eq σ =
      (((eval E C n ⟨.ext a, v⟩ (C.fns me.code) h2).exec eq σ2).1, A1 ++ (A2 ++ ((eval E C n ⟨.ext a, v⟩ (C.fns me.code) h2).exec eq σ2).2.1),
        ((eval E C n ⟨.ext a, v⟩ (C.fns me.code) h2).exec eq σ2).2.2) := by
  obtain ⟨g2, _⟩ := hx.good L hC hg
  refine (bind_ok ho).trans ?_
  have h4 : (getRef E C (.ext a) (.pub k) h1).exec eq σ1 = (.ok (.ext m) h1, [], σ1) := by
    simp [getRef, getPub, hi, hk, hl, Prg.exec]
  have hx' : (evalF E C (run E C (n + 1)) fr x h1).exec eq σ1 = _ := hx
  rw [bind_ok h4, bind_ok hx']
  simp only [callVal, g2.inv.meth m me hm, propOf, Option.getD_none, List.nil_append]
  rfl

/-- **A method passed without its receiver** (req state.field.this-binding): the value of `o.k` is the function itself, the same for every
  instance, and a call of it by a caller that has only the function evaluates the body with the `this` of that call,
  `undefined` or, for an event handler, the element; the instance `o` does not matter. -/
theorem detached_this (L : EnvObj E) (hC : C.Ordered) (hg : Good C h1 σ1) (ho : Runs E C eq (n + 1) fr o h σ (.ext a) h1 A1 σ1)
    (hi : instAt h1 a = some (c, els)) (hk : propOf els k.pk = none) (hl : C.look c k = some (.meth m)) (hm : C.meths[m]? = some me)
    (ht : Runs E C eq (n + 1) fr t h1 σ1 u h2 A2 σ2) (hx : Runs E C eq (n + 1) fr x h2 σ2 v h3 A3 σ3) :
    Runs E C eq (n + 1) fr (.get o (.pub k)) h σ (.ext m) h1 A1 σ1 ∧
    (eval E C (n + 1) fr (.callV (.get o (.pub k)) t x) h).exec eq σ =
      (((eval E C n ⟨u, v⟩ (C.fns me.code) h3).exec eq σ3).1, A1 ++ (A2 ++ (A3 ++ ((eval E C n ⟨u, v⟩ (C.fns me.code) h3).exec eq σ3).2.1)),
        ((eval E C n ⟨u, v⟩ (C.fns me.code) h3).exec eq σ3).2.2) := by
  obtain ⟨g2, _⟩ := ht.good L hC hg
  obtain ⟨g3, _⟩ := hx.good L hC g2
  have h4 : Runs E C eq (n + 1) fr (.get o (.pub k)) h σ (.ext m) h1 A1 σ1 := by
    refine (bind_ok ho).trans ?_
    simp [getRef, getPub, hi, hk, hl, Prg.exec]
  refine ⟨h4, (bind_ok h4).trans ?_⟩
  have ht' : (evalF E C (run E C (n + 1)) fr t h1).exec eq σ1 = _ := ht
  have hx' : (evalF E C (run E C (n + 1)) fr x h2).exec eq σ2 = _ := hx
  rw [bind_ok ht', bind_ok hx']
  simp only [callVal, g3.inv.meth m me hm, propOf, Option.getD_none]
  rfl

/-- **An arrow function keeps the `this` of its creation** (req state.field.this-binding): a function object created by an arrow function
  where `this` is `t0` runs its body with `this` = `t0`, whatever `this` the caller gives; `hj` holds at the creation
  (`arrow_created`) and in every later state (`Grow.fn`). -/
theorem arrow_this {j code : Nat} {t0 : XJ P} (hf : Runs E C eq (n + 1) fr f h σ (.ext j) h1 A1 σ1)
    (ht : Runs E C eq (n + 1) fr t h1 σ1 u h2 A2 σ2) (hx : Runs E C eq (n + 1) fr x h2 σ2 v h3 A3 σ3)
    (hj : recAt h3 j = some ⟨.fn, code, [(.sym 0, t0)]⟩) :
    (eval E C (n + 1) fr (.callV f t x) h).exec eq σ =
      (((eval E C n ⟨t0, v⟩ (C.fns code) h3).exec eq σ3).1, A1 ++ (A2 ++ (A3 ++ ((eval E C n ⟨t0, v⟩ (C.fns code) h3).exec eq σ3).2.1)),
        ((eval E C n ⟨t0, v⟩ (C.fns code) h3).exec eq σ3).2.2) := by
  refine (bind_ok hf).trans ?_
  have ht' : (evalF E C (run E C (n + 1)) fr t h1).exec eq σ1 = _ := ht
  have hx' : (evalF E C (run E C (n + 1)) fr x h2).exec eq σ2 = _ := hx
  rw [bind_ok ht', bind_ok hx']
  simp only [callVal, hj, propOf, ite_true, Option.getD_some]
  rfl

/-- The function object that an arrow function creates. -/
theorem arrow_created (code : Nat) (h : H P) (σ : Nat → SV P) :
    ∃ j h', Runs E C eq n fr (.arrow code) h σ (.ext j) h' [] σ ∧ recAt h' j = some ⟨.fn, code, [(.sym 0, fr.this)]⟩ := by
  refine ⟨h.objs.length, { h with objs := h.objs ++ [(⟨.fn, code, [(.sym 0, fr.this)]⟩ : Rec P).enc] }, rfl, ?_⟩
  rw [recAt_push (h := h) rfl, ite_eq_left rfl, dec_enc]

/-- **An arrow function stored in a class field keeps the instance** (req state.field.this-binding). The initializer `k = () => …` of the
  instance `a` (its frame has `this` = the instance, `run` for `.init`) gives the instance an own property that holds a function
  object; in every later state of the program, a call of that function by any caller evaluates its body with `this` = the
  instance. -/
theorem arrow_field_this {i code : Nat} {arg : XJ P} (hi : instAt h i = some (c, els)) (σ : Nat → SV P) :
    ∃ j h' els', (execElem E C (evalF E C (run E C n) ⟨.ext i, arg⟩) i (.own k (.arrow code)) h).exec eq σ = (.ok () h', [], σ) ∧
      instAt h' i = some (c, els') ∧ propOf els' k.pk = some (.ext j) ∧
      ∀ (n' : Nat) (fr' : Frame P) (f t x : Ex P) (u v : XJ P) (g0 g1 g2 g3 : H P) (τ0 τ1 τ2 τ3 : Nat → SV P) (B1 B2 B3 : List (Prg.Act (SV P))), Grow h' g3 →
        Runs E C eq (n' + 1) fr' f g0 τ0 (.ext j) g1 B1 τ1 → Runs E C eq (n' + 1) fr' t g1 τ1 u g2 B2 τ2 →
        Runs E C eq (n' + 1) fr' x g2 τ2 v g3 B3 τ3 →
        ((eval E C (n' + 1) fr' (.callV f t x) g0).exec eq τ0).1 = ((eval E C n' ⟨.ext i, v⟩ (C.fns code) g3).exec eq τ3).1 ∧
        ((eval E C (n' + 1) fr' (.callV f t x) g0).exec eq τ0).2.2 = ((eval E C n' ⟨.ext i, v⟩ (C.fns code) g3).exec eq τ3).2.2 := by
  let h1 : H P := { h with objs := h.objs ++ [(⟨.fn, code, [(.sym 0, .ext i)]⟩ : Rec P).enc] }
  have hrec := recAt_push (h := h) (h' := h1) rfl
  have hj : recAt h1 h.objs.length = some ⟨.fn, code, [(.sym 0, .ext i)]⟩ := by rw [hrec, ite_eq_left rfl, dec_enc]
  have hi1 : recAt h1 i = some ⟨.inst, c, els⟩ := by
    rw [hrec, ite_eq_right (Nat.ne_of_lt (recAt_lt (instAt_iff.mp hi)))]; exact instAt_iff.mp hi
  obtain ⟨h', h2, _, _, h4⟩ := setEls_run hi1 (fun els => putKey els k.pk (.ext h.objs.length))
  have hne : h.objs.length ≠ i := Nat.ne_of_gt (recAt_lt (instAt_iff.mp hi))
  refine ⟨h.objs.length, h', putKey els k.pk (.ext h.objs.length), ?_, instAt_iff.mpr ((h4 i).trans (ite_eq_left rfl)), by simp [propOf_putKey],
    fun n' fr' f t x u v g0 g1 g2 g3 τ0 τ1 τ2 τ3 B1 B2 B3 hg hf ht hx => ?_⟩
  · have e1 : (evalF E C (run E C n) ⟨.ext i, arg⟩ (.arrow code) h).exec eq σ = (.ok (.ext h.objs.length) h1, [], σ) := rfl
    refine (bind_ok e1).trans ?_
    have e2 : putOwn i k (.ext h.objs.length) h1 = .ret (.ok () h') := h2
    rw [e2]; rfl
  · have := arrow_this hf ht hx (hg.fn _ _ _ (((h4 _).trans (ite_eq_right hne)).trans hj))
    rw [this]; exact ⟨rfl, rfl⟩

end this

end SvelteReactivity.Pkg04State10
