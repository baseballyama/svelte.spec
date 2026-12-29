/-
  Annex D.1, package 05-derived-effects-05: assignments to a derived variable with the operators `&&=`, `||=` and `??=`
  (derived.override, state.decl.logical-assignment). They read the derived, evaluate the right operand only when ECMAScript would, and
  perform AssignDerived also when they short-circuit.
-/
import SvelteReactivity.Pkg05DerivedEffects05Fields

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-- The logical assignment operators. -/
inductive LogOp where
  | and
  | or
  | nullish
  deriving DecidableEq, Repr

/-- Whether the operator evaluates its right operand if the left one is `v` (ECMA-262, sec-assignment-operators). -/
def LogOp.takes : LogOp → Val → Bool
  | .and, v => truthy v
  | .or, v => !truthy v
  | .nullish, v => v.nullish

/-- `d op= right`, for the derived `k` that the variable `d` names. -/
def logical (op : LogOp) (k : Nat) (right : Code) : Code :=
  (readRef (.der k)).then fun v => if op.takes v then right.then (writeRef (.der k)) else writeRef (.der k) v

/-- The reads that a tracked read of the derived `k` records. -/
def readAcc (m : Mode) (k : Nat) (st : St) (acc : List (Dep Cmp)) : List (Dep Cmp) := (readSig upd m true (.der k) st acc).acc

/-- A read of the variable is a read of the derived. -/
theorem var_read {m : Mode} {k : Nat} (hm : m.below k = true) {st : St} (hd : st.host.dlive k = true) (acc : List (Dep Cmp)) :
    exec upd m (readRef (.der k)) st acc = ⟨readSt k st, (readSt k st).d.cur (.der k), readAcc m k st acc⟩ := by
  obtain ⟨h1, h2⟩ := read_eq hm true st acc
  have h : exec upd m (readRef (.der k)) st acc = readSig upd m true (.der k) st acc := by
    simp only [readRef, exec, hd, ite_true]
    cases h : (readSig upd m true (.der k) st acc).res <;> simp only [Code.done, exec] <;> rw [← h]
  rw [h, ← h2, ← h1]; rfl

/-- An assignment to the variable is AssignDerived. -/
theorem var_write {m : Mode} {k : Nat} {st : St} (hd : st.host.dlive k = true) (v : Val) (acc : List (Dep Cmp)) :
    exec upd m (writeRef (.der k) v) st acc = assignD upd m k v st acc := by
  simp only [writeRef, exec, hd, ite_true]
  cases h : (assignD upd m k v st acc).res <;> simp only [Code.done, exec] <;> rw [← h]

/-- **A logical assignment that short-circuits** (derived.override). Let code that is not the function of a derived evaluate `d op= right`, and let the
  current value `v` of `d` be one for which the operator does not evaluate its right operand. Then, whatever `right` is (it can throw, call or log):
  * the run is the read of `d` and then AssignDerived of `v` to `d`. It has the value `v`, and nothing of `right` happens;
  * `d` changes, so its readers are notified, exactly if `v` is `NaN`. -/
theorem logical_short {m : Mode} (hm : m.isDer = false) {op : LogOp} {k : Nat} {right : Code} {st : St} (hi : Inv st) (hd : st.host.dlive k = true)
    (hl : st.lets k = true) (hd' : (readSt k st).host.dlive k = true) {v : Val} (hv : (readSt k st).d.cur (.der k) = .ok v) (ho : op.takes v = false)
    (acc : List (Dep Cmp)) :
    exec upd m (logical op k right) st acc = ⟨assignSt k v (readSt k st), .ok v, readAcc m k st acc⟩ ∧
      ((assignSt k v (readSt k st)).d.dver k ≠ (readSt k st).d.dver k ↔ v = .nan) := by
  have hb : m.below k = true := by cases m <;> first | rfl | simp [Mode.isDer] at hm
  obtain ⟨he, i, hf, _⟩ := read_ok k hi
  rw [← he.letsE] at hl
  refine ⟨?_, ?_⟩
  · have h := var_read hb hd acc
    unfold logical
    rw [exec_then_ok (v := v) (by rw [h]; exact hv), h]
    simp only [ho, Bool.false_eq_true, ite_false]
    rw [var_write hd', assign_run hm hl]
  · have hbr : (broughtUp k (readSt k st)).d = (readSt k st).d := by
      generalize readSt k st = s at hf
      unfold broughtUp; rw [upd_fresh k { s with asn := fset s.asn k (s.asn k + 1) } hf]
    have h := assign_notifies i hl v
    rw [hbr, hv] at h
    rw [h]
    constructor
    · intro h
      by_cases hn : v = .nan
      · exact hn
      · exact absurd ⟨v, rfl, by simp [strictEq, hn]⟩ h
    · rintro rfl ⟨w, _, h⟩
      simp [strictEq] at h

/-- **A logical assignment that evaluates its right operand** (derived.override) and gets the value `w` performs AssignDerived of `w`, as `=` does. -/
theorem logical_takes {m : Mode} (hm : m.isDer = false) {op : LogOp} {k : Nat} {right : Code} {st : St} (hd : st.host.dlive k = true)
    {v : Val} (hv : (readSt k st).d.cur (.der k) = .ok v) (ho : op.takes v = true) (acc : List (Dep Cmp)) {w : Val}
    (hw : (exec upd m right (readSt k st) (readAcc m k st acc)).res = .ok w) :
    let r := exec upd m right (readSt k st) (readAcc m k st acc)
    r.st.lets k = true → r.st.host.dlive k = true →
      exec upd m (logical op k right) st acc = ⟨assignSt k w r.st, .ok w, r.acc⟩ := by
  intro r hl hd'
  have hb : m.below k = true := by cases m <;> first | rfl | simp [Mode.isDer] at hm
  have h := var_read hb hd acc
  unfold logical
  rw [exec_then_ok (v := v) (by rw [h]; exact hv), h]
  simp only [ho, ite_true]
  rw [exec_then_ok hw, var_write hd', assign_run hm hl]

/-- **CheckMutation is performed also when the assignment short-circuits** (derived.override, derived.unsafe-mutation): inside the function of another derived it throws `state_unsafe_mutation`, and
  assigns nothing. -/
theorem logical_unsafe {j : Nat} {op : LogOp} {k : Nat} {right : Code} {st : St} (hj : k < j) (hd : st.host.dlive k = true)
    (hd' : (readSt k st).host.dlive k = true) {v : Val} (hv : (readSt k st).d.cur (.der k) = .ok v) (ho : op.takes v = false) (acc : List (Dep Cmp)) :
    exec upd (.derived j) (logical op k right) st acc = ⟨readSt k st, .error (.err "state_unsafe_mutation"), readAcc (.derived j) k st acc⟩ := by
  have h := var_read (m := .derived j) (by simp [Mode.below, hj]) hd acc
  unfold logical
  rw [exec_then_ok (v := v) (by rw [h]; exact hv), h]
  simp only [ho, Bool.false_eq_true, ite_false]
  rw [var_write hd']
  simp [assignD, Mode.isDer]

end SvelteReactivity.Pkg05DerivedEffects05
