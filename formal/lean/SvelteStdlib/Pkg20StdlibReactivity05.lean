/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: the exact condition under which
  a reaction that called a reading method of a `SvelteDate` without arguments is notified
  (sec-sveltedate-reading, lib.reactivity.date.getter, lib.reactivity.date.getter-isolated,
  lib.reactivity.date.getter-read-between), for every history that mixes writes with calls by any
  code.

  `SDate.getter_exact` has no call between the writes, and `SDate.no_lost_change_host` is one
  direction. Here a history is a list of operations `SDate.Op` (writing methods, and Gets of a
  method derived by any code, IsDirty included). `evals` lists the results of the evaluations of
  the derived of a method that a history makes, read off the writes and the calls alone (no
  version occurs in it), and `Changed` is the definition of a change of sec-sveltedate-reading: an
  evaluation whose result is not IsStrictlyEqual to the result of the evaluation before it.
  `notified_exact` proves that the versions of `SDate` compute exactly this, and
  `notified_read_between` is lib.reactivity.date.getter-read-between.
-/
import SvelteStdlib.Date

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open SDate

variable {T R M : Type} [DecidableEq M]

/-- The laws of IsStrictlyEqual that the theorems use (ECMA-262 IsStrictlyEqual,
    sec-reactivity-equality): on time values it implies identity (time values are integral Numbers
    or NaN, never -0, ECMA-262 TimeClip); on results it is symmetric and transitive. It is not
    assumed to be reflexive: NaN is not IsStrictlyEqual to itself. -/
structure Laws (O : Oracle T R M) : Prop where
  timeId : ∀ a b, O.seqT a b = true → a = b
  symm : ∀ a b, O.seqR a b = true → O.seqR b a = true
  trans : ∀ a b c, O.seqR a b = true → O.seqR b c = true → O.seqR a c = true

/-- The results of the evaluations of the derived of the reading method `m` that a history makes
    (sec-sveltedate-reading): `t` is the value of [[TimeSource]] and `stale` tells whether it
    changed since the last evaluation. A call of `m` evaluates the derived exactly when it did
    (sec-updatederived); a write of an IsStrictlyEqual time value is no change (sec-internalset). -/
def evals (O : Oracle T R M) (m : M) : T → Bool → List (Op T M) → List R
  | _, _, [] => []
  | t, stale, .write t' :: os => if O.seqT t t' then evals O m t stale os else evals O m t' true os
  | t, stale, .read m' :: os =>
    if m' = m ∧ stale = true then O.res m t :: evals O m t false os else evals O m t stale os

/-- A change of a result (sec-sveltedate-reading): `Changed seq x ys` when some result of `ys` is not
    IsStrictlyEqual to the one before it, `x` being the one before the first. -/
def Changed (seq : R → R → Bool) : R → List R → Prop
  | _, [] => False
  | x, y :: ys => seq x y = false ∨ Changed seq y ys

/-- [[DateValue]] after a history that starts at the time value `t` (sec-sveltedate-writing). -/
def timeOf : T → List (Op T M) → T
  | t, [] => t
  | _, .write t' :: os => timeOf t' os
  | t, .read _ :: os => timeOf t os

theorem run_append (O : Oracle T R M) (σ : St T R M) (a b : List (Op T M)) :
    run O σ (a ++ b) = run O (run O σ a) b := by
  induction a generalizing σ with
  | nil => rfl
  | cons o a ih => exact ih _

theorem run_time (O : Oracle T R M) (σ : St T R M) (os : List (Op T M)) :
    (run O σ os).time = timeOf σ.time os := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | write t =>
      have h : (write O σ t).time = t := by unfold write; split <;> rfl
      simp only [run, step, timeOf]; rw [ih, h]
    | read m => simp only [run, step, timeOf]; rw [ih, refresh_time]

theorem seq_congr {O : Oracle T R M} (L : Laws O) {a b : R} (h : O.seqR a b = true) (v : R) :
    O.seqR a v = O.seqR b v := by
  cases h1 : O.seqR a v with
  | true => exact (L.trans _ _ _ (L.symm _ _ h) h1).symm
  | false => cases h2 : O.seqR b v with
    | false => rfl
    | true => rw [L.trans _ _ _ h h2] at h1; cases h1

/-- The induction behind `notified_exact`: `y` is the result of the last evaluation of the derived,
    whose cell `c` holds it or a value IsStrictlyEqual to it (sec-setderivedvalue). -/
theorem exact_aux {O : Oracle T R M} (L : Laws O) (m : M) : ∀ (os : List (Op T M)) (σ : St T R M) (c : DCell R)
    (y : R) (stale : Bool), SDate.Inv σ → σ.ders m = some c → c.seen ≤ σ.tver → (stale = true ↔ c.seen ≠ σ.tver) →
    (y = c.val ∨ O.seqR c.val y = true) →
    ((refresh O (run O σ os) m).2.ver ≠ c.ver ↔ Changed O.seqR y (evals O m σ.src stale (os ++ [.read m])))
  | [], σ, c, y, stale, hi, hc, _, hst, hy => by
    unfold SDate.Inv at hi
    simp only [run, List.nil_append, evals, true_and]
    rw [refresh_some O σ m c hc, hi]
    have e : O.seqR c.val (O.res m σ.time) = O.seqR y (O.res m σ.time) := by
      rcases hy with rfl | hy
      · rfl
      · exact seq_congr L hy _
    cases stale with
    | false =>
      have hs : c.seen = σ.tver := Classical.not_not.mp (fun h => by simpa using hst.mpr h)
      simp [hs, Changed]
    | true =>
      have hs : c.seen ≠ σ.tver := hst.mp rfl
      simp only [hs, ite_false, ite_true, Changed, or_false]
      rw [e]
      cases O.seqR y (O.res m σ.time) <;> simp
  | .write t :: os, σ, c, y, stale, hi, hc, hle, hst, hy => by
    have hi' : SDate.Inv (write O σ t) := inv_step O L.timeId σ (.write t) hi
    simp only [run, step, List.cons_append, evals]
    by_cases hs : O.seqT σ.src t = true
    · have hw : write O σ t = { σ with time := t } := by simp [write, hs]
      rw [hw] at hi' ⊢
      simp only [hs, ite_true]
      exact exact_aux L m os { σ with time := t } c y stale hi' hc hle hst hy
    · have hw : write O σ t = { σ with time := t, src := t, tver := σ.tver + 1 } := by simp [write, hs]
      rw [hw] at hi' ⊢
      simp only [hs]
      exact exact_aux L m os { σ with time := t, src := t, tver := σ.tver + 1 } c y true hi' hc
        (by simp only; omega) (by simp only [true_iff]; omega) hy
  | .read m' :: os, σ, c, y, stale, hi, hc, hle, hst, hy => by
    have hi' : SDate.Inv (refresh O σ m').1 := inv_step O L.timeId σ (.read m') hi
    simp only [run, step, List.cons_append, evals]
    by_cases e : m' = m
    · subst e
      cases stale with
      | false =>
        have hs : c.seen = σ.tver := Classical.not_not.mp (fun h => by simpa using hst.mpr h)
        have hr : (refresh O σ m').1 = σ := by rw [refresh_some O σ m' c hc]; simp [hs]
        rw [hr]
        simpa using exact_aux L m' os σ c y false hi hc hle hst hy
      | true =>
        have hs : c.seen ≠ σ.tver := hst.mp rfl
        have ⟨hcell, hseen⟩ := refresh_cell O σ m'
        have hv : (refresh O σ m').2 = if O.seqR c.val (O.res m' σ.time) then { c with seen := σ.tver }
            else ⟨O.res m' σ.time, c.ver + 1, σ.tver⟩ := by
          rw [refresh_some O σ m' c hc]; simp [hs]
        have hyv : O.seqR c.val (O.res m' σ.time) = O.seqR y (O.res m' σ.time) := by
          rcases hy with rfl | hy
          · rfl
          · exact seq_congr L hy _
        have hsrc : σ.src = σ.time := hi
        simp only [true_and, ite_true, Changed]
        by_cases hq : O.seqR c.val (O.res m' σ.time) = true
        · simp only [hq, ite_true] at hv
          have ih := exact_aux L m' os (refresh O σ m').1 (refresh O σ m').2 (O.res m' σ.time) false hi' hcell
            (by rw [hseen, refresh_tver]; exact Nat.le_refl _) (by rw [hseen, refresh_tver]; simp)
            (Or.inr (by rw [hv]; exact hq))
          rw [refresh_src] at ih
          have hver : (refresh O σ m').2.ver = c.ver := by rw [hv]
          rw [hver] at ih
          rw [ih, hsrc, ← hyv, hq]
          simp
        · simp only [hq] at hv
          have hver : (refresh O σ m').2.ver = c.ver + 1 := by rw [hv]; rfl
          have hh : Hist m' (c.ver + 1) (refresh O σ m').2.val (refresh O σ m').1 :=
            ⟨_, hcell, by omega, fun _ => rfl⟩
          have h2 := ((hist_refresh O m' m' _ _ _ (hist_run O m' _ _ _ os hh)).2 rfl).1
          rw [hsrc, ← hyv]
          constructor
          · intro _; left; simpa using hq
          · intro _; omega
    · have hr := refresh_other O σ m' m (fun h => e h.symm)
      have ih := exact_aux L m os (refresh O σ m').1 c y stale hi' (by rw [hr]; exact hc)
        (by rw [refresh_tver]; exact hle) (by rw [refresh_tver]; exact hst) hy
      rw [refresh_src] at ih
      simpa [e] using ih

/-- **The exact re-run condition** (lib.reactivity.date.getter, lib.reactivity.date.getter-isolated,
    lib.reactivity.date.getter-read-between, lib.reactivity.date.invalid). A reaction calls the
    reading method `m` of any date without arguments and sees `x`; then any history of writes and of
    calls of any reading methods by any code runs. The reaction is notified exactly when the result of
    `m` changed after its call, as sec-sveltedate-reading defines it: some evaluation of the derived of
    `m`, the one that checks the reaction included, gave a result that is not IsStrictlyEqual to the
    result of the evaluation before it. The evaluations are given by the writes and calls alone. -/
theorem notified_exact {O : Oracle T R M} (L : Laws O) (σ : St T R M) (hi : SDate.Inv σ) (m : M) (os : List (Op T M)) :
    notified O (run O (readNo O σ m).2.2 os) (readNo O σ m).2.1 ↔
      Changed O.seqR (readNo O σ m).1 (evals O m σ.time false (os ++ [.read m])) := by
  have ⟨hcell, hseen⟩ := refresh_cell O σ m
  have hi' : SDate.Inv (refresh O σ m).1 := inv_step O L.timeId σ (.read m) hi
  have h := exact_aux L m os (refresh O σ m).1 (refresh O σ m).2 (refresh O σ m).2.val false hi' hcell
    (by rw [hseen, refresh_tver]; exact Nat.le_refl _) (by rw [hseen, refresh_tver]; simp) (Or.inl rfl)
  rw [refresh_src, show σ.src = σ.time from hi] at h
  exact h

/-- Some call of `m` in the history gave a result that is not IsStrictlyEqual to `x`. -/
def CallDiffers (O : Oracle T R M) (m : M) (x : R) : T → List (Op T M) → Prop
  | _, [] => False
  | _, .write t' :: os => CallDiffers O m x t' os
  | t, .read m' :: os => (m' = m ∧ O.seqR x (O.res m t) = false) ∨ CallDiffers O m x t os

/-- `CallDiffers` in terms of the history: it splits at a call of `m` made while the result of the
    host's method differed from `x` (lib.reactivity.date.getter-read-between). -/
theorem callDiffers_iff (O : Oracle T R M) (m : M) (x : R) : ∀ (os : List (Op T M)) (t : T),
    CallDiffers O m x t os ↔
      ∃ os1 os2, os = os1 ++ .read m :: os2 ∧ O.seqR x (O.res m (timeOf t os1)) = false
  | [], t => by
    simp only [CallDiffers, false_iff]
    rintro ⟨os1, os2, h, _⟩
    cases os1 <;> simp at h
  | .write t' :: os, t => by
    simp only [CallDiffers]
    rw [callDiffers_iff O m x os t']
    constructor
    · rintro ⟨a, b, rfl, h⟩; exact ⟨.write t' :: a, b, rfl, h⟩
    · rintro ⟨a, b, he, h⟩
      cases a with
      | nil => simp at he
      | cons o a =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨a, b, rfl, h⟩
  | .read m' :: os, t => by
    simp only [CallDiffers]
    rw [callDiffers_iff O m x os t]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨a, b, rfl, h⟩)
      · exact ⟨[], os, rfl, h⟩
      · exact ⟨.read m' :: a, b, rfl, h⟩
    · rintro ⟨a, b, he, h⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Op.read.injEq] at he
        exact Or.inl ⟨he.1, h⟩
      | cons o a =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Or.inr ⟨a, b, rfl, h⟩

theorem changed_callDiffers {O : Oracle T R M} (L : Laws O) (m : M) (x : R) : ∀ (os : List (Op T M)) (t : T) (y : R)
    (stale : Bool), O.seqR x y = true → (stale = false → O.seqR x (O.res m t) = true) →
    (Changed O.seqR y (evals O m t stale os) ↔ CallDiffers O m x t os)
  | [], _, _, _, _, _ => by simp [evals, Changed, CallDiffers]
  | .write t' :: os, t, y, stale, hy, hs => by
    simp only [evals, CallDiffers]
    by_cases hq : O.seqT t t' = true
    · have := L.timeId _ _ hq; subst this
      simp only [hq, ite_true]; exact changed_callDiffers L m x os t y stale hy hs
    · simp only [hq]; exact changed_callDiffers L m x os t' y true hy (fun h => by cases h)
  | .read m' :: os, t, y, stale, hy, hs => by
    simp only [evals, CallDiffers]
    by_cases e : m' = m
    · subst e
      cases stale with
      | false =>
        have := hs rfl
        simp only [Bool.false_eq_true, and_false, ite_false, this, Bool.true_eq_false, false_or]
        exact changed_callDiffers L m' x os t y false hy hs
      | true =>
        simp only [and_true, ite_true, Changed, true_and]
        rw [← seq_congr L hy]
        cases hq : O.seqR x (O.res m' t) with
        | false => simp
        | true =>
          simp only [Bool.true_eq_false, false_or]
          exact changed_callDiffers L m' x os t _ false hq (fun _ => hq)
    · simp only [e, false_and, ite_false, false_or]
      exact changed_callDiffers L m x os t y stale hy hs

theorem callDiffers_snoc (O : Oracle T R M) (m : M) (x : R) : ∀ (os : List (Op T M)) (t : T),
    CallDiffers O m x t (os ++ [.read m]) ↔ CallDiffers O m x t os ∨ O.seqR x (O.res m (timeOf t os)) = false
  | [], t => by simp [CallDiffers, timeOf]
  | .write t' :: os, t => by
    simp only [List.cons_append, CallDiffers, timeOf]; exact callDiffers_snoc O m x os t'
  | .read m' :: os, t => by
    simp only [List.cons_append, CallDiffers, timeOf]
    rw [callDiffers_snoc O m x os t, or_assoc]

/-- The calls of a history without a write after the last evaluation evaluate nothing
    (sec-updatederived). -/
theorem evals_reads (O : Oracle T R M) (m : M) (t : T) : ∀ ms : List M, evals O m t false (ms.map .read) = []
  | [] => rfl
  | _ :: ms => by simp [evals, evals_reads O m t ms]

/-- **A call between the writes** (lib.reactivity.date.getter-read-between). A reaction calls the
    reading method `m` without arguments and sees `x`; then any history of writes and calls runs, whose
    writes leave the result unchanged (the host's result on the final time value is IsStrictlyEqual to
    `x`). The reaction is notified exactly when the history has a call of `m`, by any code, inside or
    outside a reaction, made while the result differed from `x`. -/
theorem notified_read_between {O : Oracle T R M} (L : Laws O) (σ : St T R M) (hg : Good O σ) (m : M)
    (os : List (Op T M))
    (hnet : O.seqR (readNo O σ m).1 (O.res m (run O (readNo O σ m).2.2 os).time) = true) :
    notified O (run O (readNo O σ m).2.2 os) (readNo O σ m).2.1 ↔
      ∃ os1 os2, os = os1 ++ .read m :: os2 ∧
        O.seqR (readNo O σ m).1 (O.res m (run O (readNo O σ m).2.2 os1).time) = false := by
  have ht : (readNo O σ m).2.2.time = σ.time := refresh_time O σ m
  have hxx : O.seqR (readNo O σ m).1 (readNo O σ m).1 = true := L.trans _ _ _ hnet (L.symm _ _ hnet)
  have hx : O.seqR (readNo O σ m).1 (O.res m σ.time) = true := by
    have g := good_refresh O σ m hg
    have ⟨hcell, hseen⟩ := refresh_cell O σ m
    have := (g.2 m _ hcell).2 (by rw [refresh_tver]; exact hseen)
    rw [refresh_time] at this
    rcases this with h | h
    · rw [← h]; exact hxx
    · exact h
  rw [notified_exact L σ hg.1 m os, changed_callDiffers L m _ _ _ _ false hxx (fun _ => hx),
    callDiffers_snoc, callDiffers_iff]
  simp only [run_time, ht] at hnet ⊢
  simp [hnet]

end Pkg20StdlibReactivity05
end SvelteStdlib
