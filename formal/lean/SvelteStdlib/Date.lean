/-
  Annex D (SvelteStdlib): `SvelteDate` (sec-sveltedate) in the client variant, observed through
  the version of [[TimeSource]] and of the deriveds of [[MethodDeriveds]].

  JavaScript is not formalized: the time values (`T`) and the results of the reading methods
  (`R`) are abstract types, and the host's `Date.prototype` methods and IsStrictlyEqual enter as
  the parameter `Oracle` (sec-annex-d-core-javascript). A writing method is observed through the
  time value it leaves in [[DateValue]] (the result of the host's setter is part of the oracle,
  so the model takes it as the argument of `write`).

  A derived of [[MethodDeriveds]] is modelled at the level of observation of the reactivity
  model: it records the version of [[TimeSource]] it read (`seen`); when it is read again after
  that version changed, it is re-evaluated (UpdateDerived, sec-updatederived), and its own
  version changes exactly when the new value is not StrictEquals to the old one, which is then
  kept (sec-reactivity-equality, sec-strictequals). A reaction that read it is notified when that version changed
  (IsDirty, sec-isdirty). The theorems of Annex D.1 (sec-annex-d-lean-theorems) establish these
  properties of deriveds for any acyclic graph.
-/

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace SDate

/-- The host's `Date` as seen by `SvelteDate`: IsStrictlyEqual on time values (`seqT`; NaN is
    not equal to itself) and on the results of reading methods (`seqR`), and the result of the
    reading method `m` called without arguments on a date with time value `t` (`res m t`). -/
structure Oracle (T R M : Type) where
  seqT : T → T → Bool
  seqR : R → R → Bool
  res : M → T → R

/-- A derived of [[MethodDeriveds]]: its value, its version and the version of [[TimeSource]]
    it read. -/
structure DCell (R : Type) where
  val : R
  ver : Nat
  seen : Nat

/-- A `SvelteDate` (sec-sveltedate): [[DateValue]] (`time`), the value and version of
    [[TimeSource]] (`src`, `tver`) and [[MethodDeriveds]] (`ders`). [[CreationReaction]] is not
    modelled (sec-annex-d-stdlib-simplifications). -/
structure St (T R M : Type) where
  time : T
  src : T
  tver : Nat
  ders : M → Option (DCell R)

variable {T R M : Type} [DecidableEq M]

/-- `new SvelteDate(...values)` (sec-sveltedate-constructor) creating a date with time value `t`. -/
def create (t : T) : St T R M := ⟨t, t, 0, fun _ => none⟩

/-- A writing method (sec-sveltedate-writing) that leaves the time value `t'` in [[DateValue]]
    (step 4), followed by InternalSet([[TimeSource]], [[DateValue]]) (step 5, sec-internalset). -/
def write (O : Oracle T R M) (σ : St T R M) (t' : T) : St T R M :=
  if O.seqT σ.src t' then { σ with time := t' }
  else { σ with time := t', src := t', tver := σ.tver + 1 }

/-- Pointwise update of the mapping of method deriveds. -/
def updD (f : M → Option (DCell R)) (m : M) (c : DCell R) : M → Option (DCell R) :=
  fun m' => if m' = m then some c else f m'

/-- Get of the derived of the reading method `m` (steps 5 and 6 of a reading method without
    arguments, sec-sveltedate-reading): created on the first call, re-evaluated when the version
    of [[TimeSource]] it read has changed (UpdateDerived, sec-updatederived), with a new version
    only if its value is not StrictEquals to the old one. Returns the state and the derived. -/
def refresh (O : Oracle T R M) (σ : St T R M) (m : M) : St T R M × DCell R :=
  match σ.ders m with
  | none =>
    let c : DCell R := ⟨O.res m σ.time, 0, σ.tver⟩
    ({ σ with ders := updD σ.ders m c }, c)
  | some c =>
    if c.seen = σ.tver then (σ, c)
    else
      let v := O.res m σ.time
      let c' : DCell R := if O.seqR c.val v then { c with seen := σ.tver } else ⟨v, c.ver + 1, σ.tver⟩
      ({ σ with ders := updD σ.ders m c' }, c')

/-- A dependency of a reaction on a `SvelteDate`: on the derived of a reading method called
    without arguments, or on [[TimeSource]] (a reading method called with arguments, step 4.a),
    with the version it saw. -/
inductive DDep (M : Type) where
  | der (m : M) (n : Nat)
  | time (n : Nat)

/-- A reading method `m` called without arguments: its result, the dependency it records, and
    the state after it. -/
def readNo (O : Oracle T R M) (σ : St T R M) (m : M) : R × DDep M × St T R M :=
  let r := refresh O σ m
  (r.2.val, .der m r.2.ver, r.1)

/-- A reading method called with arguments: the dependency it records (its result is the
    host's, through the oracle). -/
def readArgs (σ : St T R M) : DDep M := .time σ.tver

/-- A reaction with this dependency is notified (IsDirty, sec-isdirty, which re-evaluates the
    derived first). -/
def notified (O : Oracle T R M) (σ : St T R M) : DDep M → Prop
  | .der m n => (refresh O σ m).2.ver ≠ n
  | .time n => σ.tver ≠ n

/-- `notified` as a Boolean, as the executable computes it. -/
def notifiedB (O : Oracle T R M) (σ : St T R M) : DDep M → Bool
  | .der m n => (refresh O σ m).2.ver != n
  | .time n => σ.tver != n

theorem notifiedB_iff (O : Oracle T R M) (σ : St T R M) (d : DDep M) : notifiedB O σ d = true ↔ notified O σ d := by
  cases d <;> simp [notifiedB, notified]

/-- An operation: a writing method, or a reading method without arguments called by any
    reaction (or the re-evaluation that IsDirty makes). -/
inductive Op (T M : Type) where
  | write (t : T)
  | read (m : M)

def step (O : Oracle T R M) (σ : St T R M) : Op T M → St T R M
  | .write t => write O σ t
  | .read m => (refresh O σ m).1

def run (O : Oracle T R M) (σ : St T R M) : List (Op T M) → St T R M
  | [] => σ
  | o :: os => run O (step O σ o) os

/-- A sequence of writes only. -/
def writes (O : Oracle T R M) (σ : St T R M) (ts : List T) : St T R M := ts.foldl (write O) σ

/-! ### Lemmas -/

@[simp] theorem write_ders (O : Oracle T R M) (σ : St T R M) (t : T) : (write O σ t).ders = σ.ders := by
  unfold write; split <;> rfl

theorem write_tver (O : Oracle T R M) (σ : St T R M) (t : T) :
    (write O σ t).tver = if O.seqT σ.src t then σ.tver else σ.tver + 1 := by
  unfold write; split <;> rfl

@[simp] theorem writes_ders (O : Oracle T R M) (σ : St T R M) (ts : List T) : (writes O σ ts).ders = σ.ders := by
  induction ts generalizing σ with
  | nil => rfl
  | cons t ts ih => simp only [writes, List.foldl] at ih ⊢; rw [ih]; simp

theorem tver_le_write (O : Oracle T R M) (σ : St T R M) (t : T) : σ.tver ≤ (write O σ t).tver := by
  rw [write_tver]; split <;> omega

theorem tver_le_writes (O : Oracle T R M) (σ : St T R M) (ts : List T) : σ.tver ≤ (writes O σ ts).tver := by
  induction ts generalizing σ with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [writes, List.foldl] at ih ⊢
    exact Nat.le_trans (tver_le_write O σ t) (ih _)

@[simp] theorem refresh_tver (O : Oracle T R M) (σ : St T R M) (m : M) : (refresh O σ m).1.tver = σ.tver := by
  unfold refresh; split
  · rfl
  · split <;> rfl

@[simp] theorem refresh_time (O : Oracle T R M) (σ : St T R M) (m : M) : (refresh O σ m).1.time = σ.time := by
  unfold refresh; split
  · rfl
  · split <;> rfl

@[simp] theorem refresh_src (O : Oracle T R M) (σ : St T R M) (m : M) : (refresh O σ m).1.src = σ.src := by
  unfold refresh; split
  · rfl
  · split <;> rfl

/-- `refresh` of a derived that exists. -/
theorem refresh_some (O : Oracle T R M) (σ : St T R M) (m : M) (c : DCell R) (hc : σ.ders m = some c) :
    refresh O σ m =
      if c.seen = σ.tver then (σ, c)
      else ({ σ with ders := updD σ.ders m (if O.seqR c.val (O.res m σ.time) then { c with seen := σ.tver }
                                             else ⟨O.res m σ.time, c.ver + 1, σ.tver⟩) },
            if O.seqR c.val (O.res m σ.time) then { c with seen := σ.tver } else ⟨O.res m σ.time, c.ver + 1, σ.tver⟩) := by
  unfold refresh; simp only [hc]

/-- `refresh` of a derived that does not exist yet. -/
theorem refresh_none (O : Oracle T R M) (σ : St T R M) (m : M) (hc : σ.ders m = none) :
    refresh O σ m = ({ σ with ders := updD σ.ders m ⟨O.res m σ.time, 0, σ.tver⟩ }, ⟨O.res m σ.time, 0, σ.tver⟩) := by
  unfold refresh; simp only [hc]

/-- After `refresh`, the mapping holds the returned derived, which has seen the current version. -/
theorem refresh_cell (O : Oracle T R M) (σ : St T R M) (m : M) :
    (refresh O σ m).1.ders m = some (refresh O σ m).2 ∧ (refresh O σ m).2.seen = σ.tver := by
  cases hc : σ.ders m with
  | none => rw [refresh_none O σ m hc]; simp [updD]
  | some c =>
    rw [refresh_some O σ m c hc]
    by_cases hs : c.seen = σ.tver
    · simp [hs, hc]
    · simp only [hs, ite_false]
      by_cases hq : O.seqR c.val (O.res m σ.time) = true <;> simp [hq, updD]

theorem refresh_other (O : Oracle T R M) (σ : St T R M) (m m' : M) (h : m' ≠ m) :
    (refresh O σ m).1.ders m' = σ.ders m' := by
  cases hc : σ.ders m with
  | none => rw [refresh_none O σ m hc]; simp [updD, h]
  | some c =>
    rw [refresh_some O σ m c hc]
    by_cases hs : c.seen = σ.tver
    · simp only [hs, ite_true]
    · simp only [hs, ite_false]; simp [updD, h]

/-- The version of a derived never decreases, and if it is unchanged so is its value. -/
theorem refresh_mono (O : Oracle T R M) (σ : St T R M) (m : M) (c : DCell R) (hc : σ.ders m = some c) :
    c.ver ≤ (refresh O σ m).2.ver ∧ ((refresh O σ m).2.ver = c.ver → (refresh O σ m).2.val = c.val) := by
  rw [refresh_some O σ m c hc]
  by_cases hs : c.seen = σ.tver
  · simp [hs]
  · simp only [hs, ite_false]
    by_cases hq : O.seqR c.val (O.res m σ.time) = true
    · simp [hq]
    · simp [hq]

/-! ### The derived of a method: versions only grow, and a version names one value -/

/-- The derived of `m` exists, its version is at least `n`, and if it is `n` its value is `x`. -/
def Hist (m : M) (n : Nat) (x : R) (σ : St T R M) : Prop :=
  ∃ c, σ.ders m = some c ∧ n ≤ c.ver ∧ (c.ver = n → c.val = x)

theorem hist_refresh (O : Oracle T R M) (m m' : M) (n : Nat) (x : R) (σ : St T R M) (h : Hist m n x σ) :
    Hist m n x (refresh O σ m').1 ∧ (m' = m → n ≤ (refresh O σ m').2.ver ∧ ((refresh O σ m').2.ver = n → (refresh O σ m').2.val = x)) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  by_cases e : m' = m
  · subst e
    have ⟨k1, k2⟩ := refresh_mono O σ m' c hc
    have key : n ≤ (refresh O σ m').2.ver ∧ ((refresh O σ m').2.ver = n → (refresh O σ m').2.val = x) :=
      ⟨Nat.le_trans h1 k1, fun hv => by
        have : c.ver = n := by omega
        rw [k2 (by omega)]; exact h2 this⟩
    exact ⟨⟨_, (refresh_cell O σ m').1, key⟩, fun _ => key⟩
  · exact ⟨⟨c, by rw [refresh_other O σ m' m (fun e' => e e'.symm)]; exact hc, h1, h2⟩, fun e' => absurd e' e⟩

theorem hist_step (O : Oracle T R M) (m : M) (n : Nat) (x : R) (σ : St T R M) (o : Op T M) (h : Hist m n x σ) :
    Hist m n x (step O σ o) := by
  cases o with
  | write t => obtain ⟨c, hc, h1, h2⟩ := h; exact ⟨c, by simp [step, hc], h1, h2⟩
  | read m' => exact (hist_refresh O m m' n x σ h).1

theorem hist_run (O : Oracle T R M) (m : M) (n : Nat) (x : R) (σ : St T R M) (os : List (Op T M)) (h : Hist m n x σ) :
    Hist m n x (run O σ os) := by
  induction os generalizing σ with
  | nil => exact h
  | cons o os ih => exact ih _ (hist_step O m n x σ o h)

theorem hist_readNo (O : Oracle T R M) (σ : St T R M) (m : M) :
    Hist m (refresh O σ m).2.ver (refresh O σ m).2.val (readNo O σ m).2.2 :=
  ⟨_, (refresh_cell O σ m).1, Nat.le_refl _, fun _ => rfl⟩

/-! ### Main theorems -/

/-- lib.reactivity.date.getter, lib.reactivity.date.getter-isolated, lib.reactivity.date.invalid:
    a reaction that called the reading method `m` without arguments, and saw `x`, is notified by
    a sequence of writes exactly when the version of [[TimeSource]] changed and the result of `m`
    on the final time value is not IsStrictlyEqual to `x`. In particular a write that changes the
    time value but not the result of `m` (`getHours()` after `setMinutes` within the hour) does
    not notify it, and a result that is NaN (`getTime()` of an invalid date) notifies it on every
    write that changes the version, since NaN is not IsStrictlyEqual to itself. -/
theorem getter_exact (O : Oracle T R M) (σ : St T R M) (m : M) (ts : List T) :
    notified O (writes O (readNo O σ m).2.2 ts) (readNo O σ m).2.1 ↔
      ((writes O (readNo O σ m).2.2 ts).tver ≠ σ.tver ∧
        O.seqR (readNo O σ m).1 (O.res m (writes O (readNo O σ m).2.2 ts).time) = false) := by
  have ⟨hcell, hseen⟩ := refresh_cell O σ m
  have ht := refresh_tver O σ m
  simp only [readNo, notified]
  generalize (refresh O σ m).2 = c at hcell hseen ⊢
  generalize (refresh O σ m).1 = σ1 at hcell ht ⊢
  generalize hσ2 : writes O σ1 ts = σ2
  have hd : σ2.ders m = some c := by rw [← hσ2, writes_ders]; exact hcell
  rw [refresh_some O σ2 m c hd]
  by_cases hs : c.seen = σ2.tver
  · simp only [hs, ite_true]
    constructor
    · intro h; exact absurd rfl h
    · intro ⟨h, _⟩; exact absurd (hseen ▸ hs).symm h
  · have hne : σ2.tver ≠ σ.tver := fun e => hs (hseen.trans e.symm)
    simp only [hs, ite_false]
    by_cases hq : O.seqR c.val (O.res m σ2.time) = true
    · simp [hq]
    · simp [hq, hne]

/-- lib.reactivity.date.getter-args: a reaction that called a reading method with arguments is
    notified by a sequence of writes exactly when the version of [[TimeSource]] changed, that
    is, when some write changed the time value (InternalSet, `write_tver`). -/
theorem getter_args (O : Oracle T R M) (σ : St T R M) (ts : List T) :
    notified O (writes O σ ts) (readArgs σ) ↔ (writes O σ ts).tver ≠ σ.tver := Iff.rfl

/-- The invariant of a date when IsStrictlyEqual on time values implies identity (time values are
    integral Numbers or NaN, never -0, ECMA-262 TimeClip): [[TimeSource]] holds [[DateValue]]. -/
def Inv (σ : St T R M) : Prop := σ.src = σ.time

theorem inv_create (t : T) : Inv (create t : St T R M) := rfl

theorem inv_step (O : Oracle T R M) (hT : ∀ a b, O.seqT a b = true → a = b) (σ : St T R M) (o : Op T M)
    (h : Inv σ) : Inv (step O σ o) := by
  cases o with
  | write t =>
    show (write O σ t).src = (write O σ t).time
    unfold write; split
    · rename_i hs; exact hT _ _ hs
    · rfl
  | read m =>
    show (refresh O σ m).1.src = (refresh O σ m).1.time
    rw [refresh_src, refresh_time]; exact h

/-- lib.reactivity.date.setter-same: a writing method that leaves the time value unchanged
    (IsStrictlyEqual) changes nothing that a reaction can observe: the state is unchanged, so no
    reaction is notified. -/
theorem setter_same (O : Oracle T R M) (hT : ∀ a b, O.seqT a b = true → a = b) (σ : St T R M) (h : Inv σ)
    (t : T) (hs : O.seqT σ.time t = true) : write O σ t = σ := by
  unfold Inv at h
  have e : σ.time = t := hT _ _ hs
  unfold write; rw [h]; simp [hs]; cases σ; simp_all

/-- No lost change (lib.reactivity.date.getter, sec-reactive-builtins): a reaction calls the
    reading method `m` without arguments and sees `x`; then any sequence of writes and of reads
    by any reactions runs. If the reaction is not notified, calling `m` again now returns `x`
    itself. -/
theorem no_lost_change (O : Oracle T R M) (σ : St T R M) (m : M) (os : List (Op T M))
    (hn : ¬ notified O (run O (readNo O σ m).2.2 os) (readNo O σ m).2.1) :
    (readNo O (run O (readNo O σ m).2.2 os) m).1 = (readNo O σ m).1 := by
  have hh := hist_run O m _ _ _ os (hist_readNo O σ m)
  have := (hist_refresh O m m _ _ _ hh).2 rfl
  simp only [notified, readNo, Classical.not_not] at hn ⊢
  exact this.2 hn

/-- lib.reactivity.date.shared: the derived of a reading method is shared by all its readers. A
    reaction A calls `m` without arguments, then any operations run, then a reaction B calls `m`,
    then any operations run: whenever B is notified, so is A (A saw an older or the same version
    of the shared derived; versions only grow). -/
theorem shared (O : Oracle T R M) (σ : St T R M) (m : M) (os os' : List (Op T M)) :
    notified O (run O (readNo O (run O (readNo O σ m).2.2 os) m).2.2 os') (readNo O (run O (readNo O σ m).2.2 os) m).2.1 →
    notified O (run O (readNo O (run O (readNo O σ m).2.2 os) m).2.2 os') (readNo O σ m).2.1 := by
  have ha := hist_run O m _ _ _ os (hist_readNo O σ m)
  simp only [readNo] at ha ⊢
  generalize run O (refresh O σ m).1 os = τ at ha ⊢
  have hab := ((hist_refresh O m m _ _ _ ha).2 rfl).1
  have hb' := hist_run O m _ _ _ os' (hist_readNo O τ m)
  simp only [readNo] at hb'
  have hfin := ((hist_refresh O m m _ _ _ hb').2 rfl).1
  simp only [notified]
  omega

end SDate
end SvelteStdlib
