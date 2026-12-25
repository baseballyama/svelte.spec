/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-05: the theorems of the programs of
  Pkg20StdlibReactivity05World.lean (sec-sveltedate): `constructor_reads`, `rerun_exact`,
  `rerun_read_between`, `coercion_result`, `coercion_rerun`, `shared_fresh`, `shared_call`,
  `setter_returns`, and the two programs in which the earlier algorithm (`Rule.written`) breaks
  lib.reactivity.date.shared.
-/
import SvelteStdlib.Pkg20StdlibReactivity05World

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity05

open SDate

variable {T R M A N X : Type} [DecidableEq M]

/-- The laws of the host that the theorems use: those of IsStrictlyEqual (`Laws`), and that
    `Date.prototype.toString` and `Date.prototype.valueOf` return no Object (ECMA-262). -/
structure HLaws (H : Host T R M A N X) : Prop extends Laws H.toOracle where
  strPrim : ∀ t, H.isObj (H.res H.mStr t) = false
  valPrim : ∀ t, H.isObj (H.res H.mVal t) = false

/-! ### Reads evaluate nothing that a later check would not -/

theorem refresh_twice (O : Oracle T R M) (σ : St T R M) (m m' : M) :
    (refresh O (refresh O σ m').1 m).2 = (refresh O σ m).2 := by
  by_cases e : m' = m
  · subst e
    have ⟨hcell, hseen⟩ := refresh_cell O σ m'
    rw [refresh_some O _ m' _ hcell]
    simp [hseen, refresh_tver]
  · have ho := refresh_other O σ m' m (fun h => e h.symm)
    cases hc : σ.ders m with
    | none => rw [refresh_none O σ m hc, refresh_none O _ m (ho.trans hc)]; simp
    | some c =>
      rw [refresh_some O σ m c hc, refresh_some O _ m c (ho.trans hc)]
      simp only [refresh_tver, refresh_time]
      split <;> rfl

theorem notified_reads (O : Oracle T R M) : ∀ (ms : List M) (σ : St T R M) (d : DDep M),
    notified O (run O σ (ms.map .read)) d ↔ notified O σ d
  | [], _, _ => Iff.rfl
  | m :: ms, σ, d => by
    simp only [List.map_cons, run, step]
    rw [notified_reads O ms]
    cases d with
    | time n => simp [notified]
    | der m' n => simp [notified, refresh_twice]

theorem refresh_reads (O : Oracle T R M) (m : M) : ∀ (ms : List M) (σ : St T R M),
    (refresh O (run O σ (ms.map .read)) m).2 = (refresh O σ m).2
  | [], _ => rfl
  | k :: ms, σ => by
    simp only [List.map_cons, run, step]
    rw [refresh_reads O m ms, refresh_twice]

theorem run_reads_tver (O : Oracle T R M) : ∀ (ms : List M) (σ : St T R M),
    (run O σ (ms.map .read)).tver = σ.tver
  | [], _ => rfl
  | k :: ms, σ => by
    simp only [List.map_cons, run, step]
    rw [run_reads_tver O ms, refresh_tver]

/-- After calls that end with one of `m`, the derived of `m` is up to date (sec-updatederived). -/
theorem run_reads_cell (O : Oracle T R M) (σ : St T R M) (ms : List M) (m : M) :
    (run O σ ((ms ++ [m]).map .read)).ders m = some (refresh O σ m).2 ∧
    (refresh O σ m).2.seen = (run O σ ((ms ++ [m]).map .read)).tver := by
  rw [run_reads_tver, List.map_append, run_append, ← refresh_reads O m ms σ]
  have h := refresh_cell O (run O σ (ms.map .read)) m
  rw [run_reads_tver] at h
  exact h

theorem run_reads_time (O : Oracle T R M) (ms : List M) (σ : St T R M) :
    (run O σ (ms.map .read)).time = σ.time := by
  rw [run_time]
  induction ms with
  | nil => rfl
  | cons m ms ih => exact ih

/-- Every value of a method derived is a result of the host's method. -/
theorem ders_val (O : Oracle T R M) : ∀ (os : List (Op T M)) (σ : St T R M),
    (∀ m c, σ.ders m = some c → ∃ t, c.val = O.res m t) →
    ∀ m c, (run O σ os).ders m = some c → ∃ t, c.val = O.res m t
  | [], _, h => h
  | o :: os, σ, h => by
    refine ders_val O os _ ?_
    intro m c hc
    cases o with
    | write t => simp only [step, write_ders] at hc; exact h m c hc
    | read m' =>
      simp only [step] at hc
      by_cases e : m = m'
      · subst e
        rw [(refresh_cell O σ m).1] at hc
        cases hc
        cases h' : σ.ders m with
        | none => rw [refresh_none O σ m h']; exact ⟨_, rfl⟩
        | some c0 =>
          obtain ⟨t0, ht0⟩ := h m c0 h'
          rw [refresh_some O σ m c0 h']
          split
          · exact ⟨t0, ht0⟩
          · split
            · exact ⟨t0, ht0⟩
            · exact ⟨_, rfl⟩
      · rw [refresh_other O σ m' m e] at hc; exact h m c hc

/-! ### The invariant of the date -/

/-- The date after the calls of the methods `ms` without arguments, under `Rule.fixed`. -/
def adv (H : Host T R M A N X) (σ : DSt T R M) (ms : List M) : DSt T R M :=
  { σ with base := run H.toOracle σ.base (ms.map .read), past := σ.past ++ ms.map .read }

theorem adv_nil (H : Host T R M A N X) (σ : DSt T R M) : adv H σ [] = σ := by simp [adv, run]

theorem adv_adv (H : Host T R M A N X) (σ : DSt T R M) (a b : List M) :
    adv H (adv H σ a) b = adv H σ (a ++ b) := by
  simp [adv, run_append, List.append_assoc]

/-- The date is the one created with the time value `t0` after the writes and calls of `past`, and no
    method derived has an [[Owner]]. -/
structure DInv (H : Host T R M A N X) (t0 : T) (σ : DSt T R M) : Prop where
  hist : σ.base = run H.toOracle (create t0) σ.past
  free : ∀ m, σ.owner m = none

theorem DInv.adv {H : Host T R M A N X} {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) (ms : List M) :
    DInv H t0 (adv H σ ms) :=
  ⟨by simp only [Pkg20StdlibReactivity05.adv]; rw [run_append, h.hist], h.free⟩

theorem DInv.good {H : Host T R M A N X} (L : HLaws H) {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) :
    Good H.toOracle σ.base := by
  rw [h.hist]; exact good_run _ L.timeId _ _ (good_create _ t0)

theorem callFlat_fixed {H : Host T R M A N X} {σ : DSt T R M} (ho : ∀ m, σ.owner m = none) (a : Agent) (m : M) :
    callFlat H .fixed σ a m = (adv H σ [m], (refresh H.toOracle σ.base m).2) := by
  unfold callFlat
  cases hc : σ.base.ders m with
  | none =>
    have : (fun m' => if m' = m then (if Rule.fixed = .written then a.ae else none) else σ.owner m') = σ.owner := by
      funext m'; by_cases e : m' = m <;> simp [e, ho]
    simp only [this]; rfl
  | some c => simp [frozen, ho m, adv, run, step]

/-- The methods that a call of `m` evaluates or finds up to date: those that the built-in method calls,
    and `m` (sec-sveltedate-reading). -/
def called (H : Host T R M A N X) (σ : DSt T R M) (m : M) : List M := innerCalls H σ m ++ [m]

theorem callNo_fixed {H : Host T R M A N X} {σ : DSt T R M} (ho : ∀ m, σ.owner m = none) (a : Agent) (m : M) :
    callNo H .fixed σ a m = (adv H σ (called H σ m), (refresh H.toOracle σ.base m).2) := by
  have hf : ∀ (e : Agent) (ks : List M) (τ : DSt T R M), (∀ m, τ.owner m = none) →
      ks.foldl (fun s k => (callFlat H .fixed s e k).1) τ = adv H τ ks := by
    intro e ks
    induction ks with
    | nil => intro τ _; exact (adv_nil H τ).symm
    | cons k ks ih =>
      intro τ hτ
      simp only [List.foldl_cons]
      rw [callFlat_fixed hτ, ih (adv H τ [k]) hτ, adv_adv]; rfl
  unfold callNo
  simp only
  rw [hf _ _ σ ho, callFlat_fixed (σ := adv H σ (innerCalls H σ m)) ho, adv_adv]
  simp only [called, adv, refresh_reads]

theorem ownsIt_fixed (σ : DSt T R M) (m : M) : ownsIt .fixed σ m = false := by simp [ownsIt]

/-- What a record of a run holds in the date with the writes and calls `past` (sec-adddependency): it
    was made after the first `pre` of them; a read without arguments recorded the derived of its method,
    which had just been brought up to date and held the result, and a read with arguments recorded
    [[TimeSource]] and has the result of the host. -/
def RecOk (H : Host T R M A N X) (t0 : T) (past : List (Op T M)) (r : Rec R M A) : Prop :=
  r.pre ≤ past.length ∧
  match r.dep with
  | .der m n => target H r.rd = some m ∧ ∃ c, (run H.toOracle (create t0) (past.take r.pre)).ders m = some c ∧
      c.ver = n ∧ c.val = r.val ∧ c.seen = (run H.toOracle (create t0) (past.take r.pre)).tver
  | .time n => target H r.rd = none ∧ (run H.toOracle (create t0 : St T R M) (past.take r.pre)).tver = n ∧
      r.val = hostRes H (run H.toOracle (create t0 : St T R M) (past.take r.pre)).time r.rd

theorem RecOk.mono {H : Host T R M A N X} {t0 : T} {past : List (Op T M)} {r : Rec R M A} (h : RecOk H t0 past r)
    (os : List (Op T M)) : RecOk H t0 (past ++ os) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  rw [List.take_append_of_le_length h1]; exact h2

/-- The value of a method derived that is up to date is the host's result, or IsStrictlyEqual to it. -/
def Fresh (H : Host T R M A N X) (t : T) (rd : Rd M A) (x : R) : Prop :=
  x = hostRes H t rd ∨ H.seqR x (hostRes H t rd) = true

theorem hostRes_target {H : Host T R M A N X} {rd : Rd M A} {m : M} (h : target H rd = some m) (t : T) :
    hostRes H t rd = H.res m t := by
  cases rd <;> simp_all [target, hostRes]

theorem refresh_fresh {H : Host T R M A N X} (L : HLaws H) {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ)
    {rd : Rd M A} {m : M} (hm : target H rd = some m) :
    Fresh H σ.base.time rd (refresh H.toOracle σ.base m).2.val := by
  have g := good_refresh H.toOracle σ.base m (h.good L)
  have ⟨hcell, hseen⟩ := refresh_cell H.toOracle σ.base m
  have := (g.2 m _ hcell).2 (by rw [refresh_tver]; exact hseen)
  rw [refresh_time] at this
  unfold Fresh; rw [hostRes_target hm]; exact this

theorem readM_fixed {H : Host T R M A N X} {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) (a : Agent)
    {rd : Rd M A} {m : M} (hm : target H rd = some m) :
    (readM H .fixed σ a [] rd m).st = adv H σ (called H σ m) ∧ (readM H .fixed σ a [] rd m).own = [] ∧
    (readM H .fixed σ a [] rd m).val = (refresh H.toOracle σ.base m).2.val ∧
    ∃ r : Rec R M A, r.rd = rd ∧ r.val = (refresh H.toOracle σ.base m).2.val ∧ RecOk H t0 (adv H σ (called H σ m)).past r ∧
      ¬ notified H.toOracle σ.base r.dep ∧ (readM H .fixed σ a [] rd m).recs = if a.ar.isSome then [r] else [] := by
  have hc := callNo_fixed (H := H) h.free a m
  refine ⟨by simp [readM, hc], by simp [readM, ownsIt_fixed], by simp [readM, hc],
    ⟨rd, .der m (refresh H.toOracle σ.base m).2.ver, (refresh H.toOracle σ.base m).2.val,
      (adv H σ (called H σ m)).past.length⟩,
    rfl, rfl, ?_, by simp [notified], by simp [readM, ownsIt_fixed, hc]⟩
  refine ⟨Nat.le_refl _, hm, (refresh H.toOracle σ.base m).2, ?_, rfl, rfl, ?_⟩
  · rw [List.take_length, ← (h.adv _).hist]; exact (run_reads_cell H.toOracle σ.base _ m).1
  · rw [List.take_length, ← (h.adv _).hist]; exact (run_reads_cell H.toOracle σ.base _ m).2

theorem first_prim {H : Host T R M A N X} (L : HLaws H) (h : Hint) (t : T) :
    H.isObj (H.res (order H h).1 t) = false := by
  cases h
  · exact L.strPrim t
  · exact L.valPrim t
  · exact L.strPrim t

/-- A read under `Rule.fixed`: it only evaluates method deriveds; its result is the host's or
    IsStrictlyEqual to it; and in a reaction it records exactly one dependency, which is valid. -/
theorem doRead_fixed {H : Host T R M A N X} (L : HLaws H) {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) (a : Agent)
    (rd : Rd M A) :
    ∃ ms, (doRead H .fixed σ a [] rd).st = adv H σ ms ∧ (doRead H .fixed σ a [] rd).own = [] ∧
      Fresh H σ.base.time rd (doRead H .fixed σ a [] rd).val ∧
      ∃ r : Rec R M A, r.rd = rd ∧ r.val = (doRead H .fixed σ a [] rd).val ∧ RecOk H t0 (adv H σ ms).past r ∧
        ¬ notified H.toOracle σ.base r.dep ∧ (doRead H .fixed σ a [] rd).recs = if a.ar.isSome then [r] else [] := by
  cases rd with
  | meth m =>
    obtain ⟨h1, h2, h3, r, hr1, hr2, hr3, hr5, hr4⟩ := readM_fixed h a (rd := .meth m) (m := m) rfl
    simp only [doRead]
    exact ⟨called H σ m, h1, h2, by rw [h3]; exact refresh_fresh L h rfl, r, hr1, by rw [h3]; exact hr2, hr3, hr5, hr4⟩
  | args m x =>
    refine ⟨[], by simp [doRead, adv_nil], rfl, Or.inl rfl,
      ⟨.args m x, .time σ.base.tver, H.resA m x σ.base.time, σ.past.length⟩, rfl, rfl, ?_, by simp [notified], rfl⟩
    rw [adv_nil]
    refine ⟨Nat.le_refl _, rfl, ?_, ?_⟩
    · simp only [List.take_length]; rw [← h.hist]
    · simp only [List.take_length]; rw [← h.hist]; rfl
  | coerce hi =>
    obtain ⟨h1, h2, h3, r, hr1, hr2, hr3, hr5, hr4⟩ := readM_fixed h a (rd := .coerce hi) (m := (order H hi).1) rfl
    have hv : ∃ t, (refresh H.toOracle σ.base (order H hi).1).2.val = H.res (order H hi).1 t := by
      refine ders_val H.toOracle (σ.past ++ [.read (order H hi).1]) (create t0) (fun _ _ hc => by simp [create] at hc) _ _ ?_
      rw [run_append, ← h.hist]; exact (refresh_cell H.toOracle σ.base _).1
    obtain ⟨t, ht⟩ := hv
    have hp : H.isObj (readM H .fixed σ a [] (.coerce hi) (order H hi).1).val = false := by
      rw [h3, ht]; exact first_prim L hi t
    have hd : doRead H .fixed σ a [] (.coerce hi) = readM H .fixed σ a [] (.coerce hi) (order H hi).1 := by
      simp [doRead, hp]
    rw [hd]
    exact ⟨called H σ (order H hi).1, h1, h2, by rw [h3]; exact refresh_fresh L h rfl, r, hr1, by rw [h3]; exact hr2, hr3, hr5, hr4⟩

/-- The reads of a run of a reaction: every read is recorded, in order, with its result. -/
theorem doReads_fixed {H : Host T R M A N X} (L : HLaws H) {t0 : T} (a : Agent) (ha : a.ar.isSome = true) :
    ∀ (rds : List (Rd M A)) (σ : DSt T R M), DInv H t0 σ →
      ∃ ms, (doReads H .fixed a σ [] rds).1 = adv H σ ms ∧
        (doReads H .fixed a σ [] rds).2.2.map Rec.rd = rds ∧
        (doReads H .fixed a σ [] rds).2.2.map Rec.val = (doReads H .fixed a σ [] rds).2.1 ∧
        ∀ r ∈ (doReads H .fixed a σ [] rds).2.2,
          RecOk H t0 (adv H σ ms).past r ∧ ¬ notified H.toOracle σ.base r.dep
  | [], σ, _ => ⟨[], by simp [doReads, adv_nil], rfl, rfl, by simp [doReads]⟩
  | rd :: rds, σ, h => by
    obtain ⟨ms, h1, h2, _, r, hr1, hr2, hr3, hr5, hr4⟩ := doRead_fixed L h a rd
    obtain ⟨ms', k1, k2, k3, k4⟩ := doReads_fixed L a ha rds (adv H σ ms) (h.adv ms)
    simp only [doReads, h1, h2, hr4, ha, ite_true]
    refine ⟨ms ++ ms', by rw [k1, adv_adv], by simp [hr1, k2], by simp [hr2, k3], ?_⟩
    intro r' hr'
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hr'
    rw [← adv_adv]
    rcases hr' with rfl | hr'
    · exact ⟨hr3.mono (ms'.map .read), hr5⟩
    · exact ⟨(k4 r' hr').1, fun hn => (k4 r' hr').2 ((notified_reads H.toOracle ms σ.base r'.dep).mpr hn)⟩

theorem isDirty_fixed {H : Host T R M A N X} : ∀ (recs : List (Rec R M A)) (σ : DSt T R M),
    (∀ m, σ.owner m = none) →
    ∃ ms, (isDirty H .fixed σ recs).2 = adv H σ ms ∧
      ((isDirty H .fixed σ recs).1 = true ↔ ∃ r ∈ recs, notified H.toOracle σ.base r.dep)
  | [], σ, _ => ⟨[], by simp [isDirty, adv_nil], by simp [isDirty]⟩
  | r :: rs, σ, h => by
    cases hd : r.dep with
    | time n =>
      by_cases hn : σ.base.tver = n
      · obtain ⟨ms, h1, h2⟩ := isDirty_fixed (H := H) rs σ h
        refine ⟨ms, by simp [isDirty, hd, hn, h1], ?_⟩
        have : ¬ notified H.toOracle σ.base (.time n) := by simpa [notified] using hn
        simp only [isDirty, hd, hn, ne_eq, not_true, ite_false, h2, List.mem_cons, exists_eq_or_imp, this, false_or]
      · refine ⟨[], by simp [isDirty, hd, hn, adv_nil], ?_⟩
        simp only [isDirty, hd, ne_eq, hn, not_false_iff, ite_true, true_iff]
        exact ⟨r, List.mem_cons_self, by rw [hd]; exact hn⟩
    | der m n =>
      have hc := callNo_fixed (H := H) h ⟨none, none⟩ m
      by_cases hn : (refresh H.toOracle σ.base m).2.ver = n
      · obtain ⟨ms, h1, h2⟩ := isDirty_fixed (H := H) rs (adv H σ (called H σ m)) h
        refine ⟨called H σ m ++ ms, by simp only [isDirty, hd, hc, hn, ne_eq, not_true, ite_false, h1, adv_adv], ?_⟩
        have : ¬ notified H.toOracle σ.base (.der m n) := by simpa [notified] using hn
        simp only [isDirty, hd, hc, hn, ne_eq, not_true, ite_false, h2, List.mem_cons, exists_eq_or_imp, this, false_or]
        have e : ∀ d, notified H.toOracle (adv H σ (called H σ m)).base d ↔ notified H.toOracle σ.base d :=
          fun d => notified_reads H.toOracle (called H σ m) σ.base d
        simp only [e]
      · refine ⟨called H σ m, by simp [isDirty, hd, hc, hn], ?_⟩
        simp only [isDirty, hd, hc, ne_eq, hn, not_false_iff, ite_true, true_iff]
        exact ⟨r, List.mem_cons_self, by rw [hd]; exact hn⟩

/-! ### The exact condition for a recorded read -/

/-- Some write of the history left a time value that is not IsStrictlyEqual to the one before it
    (lib.reactivity.date.getter-args). -/
def TimeChanged (O : Oracle T R M) : T → List (Op T M) → Prop
  | _, [] => False
  | t, .write t' :: os => O.seqT t t' = false ∨ TimeChanged O t' os
  | t, .read _ :: os => TimeChanged O t os

/-- What a recorded read saw has changed, given the writes and calls `past` (sec-sveltedate-reading):
    for a read without arguments, some evaluation of the derived of its method since the read, a last
    one made now included, gave a result not IsStrictlyEqual to that of the evaluation before it; for a
    read with arguments, some write since the read changed the time value. -/
def RecChanged (H : Host T R M A N X) (t0 : T) (past : List (Op T M)) (r : Rec R M A) : Prop :=
  match target H r.rd with
  | some m => Changed H.seqR r.val (evals H.toOracle m (timeOf t0 (past.take r.pre)) false (past.drop r.pre ++ [.read m]))
  | none => TimeChanged H.toOracle (timeOf t0 (past.take r.pre)) (past.drop r.pre)

theorem tver_changed {O : Oracle T R M} (L : Laws O) : ∀ (os : List (Op T M)) (σ : St T R M), SDate.Inv σ →
    σ.tver ≤ (run O σ os).tver ∧ ((run O σ os).tver ≠ σ.tver ↔ TimeChanged O σ.time os)
  | [], σ, _ => by simp [run, TimeChanged]
  | .write t :: os, σ, hi => by
    have ih := tver_changed L os (write O σ t) (inv_step O L.timeId σ (.write t) hi)
    have ht : (write O σ t).time = t := by unfold write; split <;> rfl
    rw [ht, write_tver, show σ.src = σ.time from hi] at ih
    simp only [run, step, TimeChanged]
    by_cases hs : O.seqT σ.time t = true
    · simp only [hs, ite_true, Bool.true_eq_false, false_or] at ih ⊢; exact ih
    · simp only [hs] at ih ⊢
      have h1 := ih.1
      simp only [Bool.false_eq_true, ite_false] at h1
      exact ⟨by omega, by simp; omega⟩
  | .read m :: os, σ, hi => by
    have ih := tver_changed L os (refresh O σ m).1 (inv_step O L.timeId σ (.read m) hi)
    rw [refresh_time, refresh_tver] at ih
    exact ih

theorem timeOf_same {O : Oracle T R M} (L : Laws O) : ∀ (os : List (Op T M)) (t : T), ¬ TimeChanged O t os →
    timeOf t os = t
  | [], _, _ => rfl
  | .write t' :: os, t, h => by
    simp only [TimeChanged, not_or, Bool.not_eq_false] at h
    have := L.timeId _ _ h.1; subst this
    exact timeOf_same L os t h.2
  | .read _ :: os, t, h => timeOf_same L os t h

/-- A reaction with a recorded read is notified exactly when what the read saw has changed. -/
theorem rec_exact {H : Host T R M A N X} (L : HLaws H) {t0 : T} {past : List (Op T M)} {r : Rec R M A}
    (h : RecOk H t0 past r) :
    notified H.toOracle (run H.toOracle (create t0) past) r.dep ↔ RecChanged H t0 past r := by
  obtain ⟨_, h2⟩ := h
  have hsplit : run H.toOracle (create t0 : St T R M) past =
      run H.toOracle (run H.toOracle (create t0) (past.take r.pre)) (past.drop r.pre) := by
    rw [← run_append, List.take_append_drop]
  have hg : Good H.toOracle (run H.toOracle (create t0 : St T R M) (past.take r.pre)) :=
    good_run _ L.timeId _ _ (good_create _ t0)
  have ht : (run H.toOracle (create t0 : St T R M) (past.take r.pre)).time = timeOf t0 (past.take r.pre) := run_time _ _ _
  rw [hsplit]
  generalize hτ : run H.toOracle (create t0 : St T R M) (past.take r.pre) = τ at h2 hg ht ⊢
  unfold RecChanged
  cases hd : r.dep with
  | der m n =>
    rw [hd] at h2
    obtain ⟨hm, c, hc, rfl, hval, hseen⟩ := h2
    rw [hm]
    have := exact_aux L.toLaws m (past.drop r.pre) τ c r.val false hg.1 hc (by omega) (by simp [hseen]) (Or.inl hval.symm)
    rw [show τ.src = τ.time from hg.1, ht] at this
    exact this
  | time n =>
    rw [hd] at h2
    obtain ⟨hm, rfl, _⟩ := h2
    rw [hm, ← ht]
    exact (tver_changed L.toLaws (past.drop r.pre) τ hg.1).2

/-- A recorded read whose dependency is not notified saw the current result of the host, or one
    IsStrictlyEqual to it. -/
theorem rec_fresh {H : Host T R M A N X} (L : HLaws H) {t0 : T} {past : List (Op T M)} {r : Rec R M A}
    (h : RecOk H t0 past r) (hn : ¬ notified H.toOracle (run H.toOracle (create t0) past) r.dep) :
    Fresh H (run H.toOracle (create t0 : St T R M) past).time r.rd r.val := by
  obtain ⟨_, h2⟩ := h
  have hsplit : run H.toOracle (create t0 : St T R M) past =
      run H.toOracle (run H.toOracle (create t0) (past.take r.pre)) (past.drop r.pre) := by
    rw [← run_append, List.take_append_drop]
  have hg : Good H.toOracle (run H.toOracle (create t0 : St T R M) (past.take r.pre)) :=
    good_run _ L.timeId _ _ (good_create _ t0)
  rw [hsplit] at hn ⊢
  generalize run H.toOracle (create t0 : St T R M) (past.take r.pre) = τ at h2 hg hn ⊢
  generalize past.drop r.pre = os at hn ⊢
  cases hd : r.dep with
  | der m n =>
    rw [hd] at h2 hn
    obtain ⟨hm, c, hc, hver, hval, hseen⟩ := h2
    have hh : Hist m n r.val τ := ⟨c, hc, by omega, fun _ => hval⟩
    have hv := ((hist_refresh H.toOracle m m _ _ _ (hist_run H.toOracle m _ _ _ os hh)).2 rfl).2
      (Classical.not_not.mp hn)
    have g2 := good_refresh H.toOracle _ m (good_run H.toOracle L.timeId τ os hg)
    have ⟨hcell, hs⟩ := refresh_cell H.toOracle (run H.toOracle τ os) m
    have := (g2.2 m _ hcell).2 (by rw [refresh_tver]; exact hs)
    rw [refresh_time, hv] at this
    unfold Fresh; rw [hostRes_target hm]; exact this
  | time n =>
    rw [hd] at h2 hn
    obtain ⟨_, rfl, hval⟩ := h2
    have hnc : ¬ TimeChanged H.toOracle τ.time os := fun hc => hn ((tver_changed L.toLaws os τ hg.1).2.mpr hc)
    left; rw [hval, run_time]; congr 1
    exact (timeOf_same L.toLaws os τ.time hnc).symm

/-! ### Flushes -/

/-- The invariant of a reaction: after a run, it recorded each of its reads, in order (`RecOk`). -/
def RxOk (H : Host T R M A N X) (t0 : T) (past : List (Op T M)) (ρ : Rx R M A) : Prop :=
  ρ.ran = true → ρ.recs.map Rec.rd = ρ.reads ∧ ∀ r ∈ ρ.recs, RecOk H t0 past r

/-- A reaction that the next flush runs (sec-flush, sec-isdirty). -/
def Due (H : Host T R M A N X) (σ : St T R M) (ρ : Rx R M A) : Prop :=
  ρ.live = true ∧ (ρ.ran = false ∨ ∃ r ∈ ρ.recs, notified H.toOracle σ r.dep)

/-- What a flush does with one reaction: `ρ` before it, `ρ'` after it and `out` the results of its run,
    if any; `σ` is the date before the flush, `past` its writes and calls after the flush. -/
structure Flushed (H : Host T R M A N X) (t0 : T) (σ : St T R M) (past : List (Op T M)) (ρ ρ' : Rx R M A)
    (out : Option (List R)) : Prop where
  live : ρ'.live = ρ.live
  reads : ρ'.reads = ρ.reads
  ok : RxOk H t0 past ρ'
  runs : out.isSome = true ↔ Due H σ ρ
  clean : ρ.live = true → ρ'.ran = true ∧ ∀ r ∈ ρ'.recs, ¬ notified H.toOracle σ r.dep
  vals : ∀ vs, out = some vs → vs = ρ'.recs.map Rec.val

theorem Due.reads {H : Host T R M A N X} (σ : DSt T R M) (ms : List M) (ρ : Rx R M A) :
    Due H (adv H σ ms).base ρ ↔ Due H σ.base ρ := by
  have e : ∀ d, notified H.toOracle (adv H σ ms).base d ↔ notified H.toOracle σ.base d :=
    fun d => notified_reads H.toOracle ms σ.base d
  simp only [Due, e]

theorem flushOne_fixed {H : Host T R M A N X} (L : HLaws H) {t0 : T} {σ : DSt T R M} (h : DInv H t0 σ) (i : Nat)
    (ρ : Rx R M A) (hρ : RxOk H t0 σ.past ρ) :
    ∃ ms, (flushOne H .fixed σ i ρ).1 = adv H σ ms ∧
      Flushed H t0 σ.base (adv H σ ms).past ρ (flushOne H .fixed σ i ρ).2.1 (flushOne H .fixed σ i ρ).2.2 := by
  by_cases hl : ρ.live = true
  · -- the check
    have hd : ∃ ms, (if ρ.ran = true then isDirty H .fixed σ ρ.recs else (true, σ)).2 = adv H σ ms ∧
        ((if ρ.ran = true then isDirty H .fixed σ ρ.recs else (true, σ)).1 = true ↔ Due H σ.base ρ) := by
      cases hr : ρ.ran with
      | false => exact ⟨[], by simp [adv_nil], by simp [Due, hl, hr]⟩
      | true =>
        obtain ⟨ms, h1, h2⟩ := isDirty_fixed (H := H) ρ.recs σ h.free
        exact ⟨ms, by simpa using h1, by simpa [Due, hl, hr] using h2⟩
    obtain ⟨ms, h1, h2⟩ := hd
    generalize hq : (if ρ.ran = true then isDirty H .fixed σ ρ.recs else (true, σ)) = q at h1 h2
    by_cases hb : q.1 = true
    · obtain ⟨ms', k1, k2, k3, k4⟩ := doReads_fixed L ⟨some i, some ρ.kind⟩ rfl ρ.reads (adv H σ ms) (h.adv ms)
      have hf : flushOne H .fixed σ i ρ =
          ((doReads H .fixed ⟨some i, some ρ.kind⟩ (adv H σ ms) [] ρ.reads).1,
            { ρ with ran := true, recs := (doReads H .fixed ⟨some i, some ρ.kind⟩ (adv H σ ms) [] ρ.reads).2.2 },
            some (doReads H .fixed ⟨some i, some ρ.kind⟩ (adv H σ ms) [] ρ.reads).2.1) := by
        simp only [flushOne, hl, ite_true, hq, hb, h1]
      rw [hf]
      refine ⟨ms ++ ms', by rw [k1, adv_adv], ⟨rfl, rfl, fun _ => ⟨k2, fun r hr => ?_⟩, ?_, fun _ => ⟨rfl, fun r hr hn => ?_⟩, ?_⟩⟩
      · rw [← adv_adv]; exact (k4 r hr).1
      · simpa using h2.mp hb
      · exact (k4 r hr).2 ((notified_reads H.toOracle ms σ.base r.dep).mpr hn)
      · intro vs hvs; simp only [Option.some.injEq] at hvs; rw [← hvs]; exact k3.symm
    · have hf : flushOne H .fixed σ i ρ = (adv H σ ms, ρ, none) := by
        simp [flushOne, hl, hq, hb, h1]
      rw [hf]
      have hnd : ¬ Due H σ.base ρ := fun hdue => hb (h2.mpr hdue)
      have hran : ρ.ran = true := by
        cases hr : ρ.ran with
        | true => rfl
        | false => exact absurd ⟨hl, Or.inl hr⟩ hnd
      refine ⟨ms, rfl, ⟨rfl, rfl, fun hr => ⟨(hρ hr).1, fun r hr' => ((hρ hr).2 r hr').mono (ms.map .read)⟩, by simp [hnd],
        fun _ => ⟨hran, fun r hr hn => hnd ⟨hl, Or.inr ⟨r, hr, hn⟩⟩⟩, by simp⟩⟩
  · have hf : flushOne H .fixed σ i ρ = (σ, ρ, none) := by simp [flushOne, hl]
    rw [hf]
    exact ⟨[], (adv_nil H σ).symm, ⟨rfl, rfl, by rw [adv_nil]; exact hρ, by simp [Due, hl], fun h' => absurd h' hl, by simp⟩⟩

/-- A flush runs exactly the reactions that are due when it starts, whatever the reactions before them
    evaluate, and leaves no reaction notified. -/
theorem flushAll_fixed {H : Host T R M A N X} (L : HLaws H) {t0 : T} : ∀ (ρs : List (Rx R M A)) (σ : DSt T R M) (i : Nat),
    DInv H t0 σ → (∀ ρ ∈ ρs, RxOk H t0 σ.past ρ) →
    ∃ ms, (flushAll H .fixed σ i ρs).1 = adv H σ ms ∧ (flushAll H .fixed σ i ρs).2.1.length = ρs.length ∧
      (flushAll H .fixed σ i ρs).2.2.length = ρs.length ∧
      ∀ (j : Nat) (ρ : Rx R M A), ρs[j]? = some ρ → ∃ (ρ' : Rx R M A) (out : Option (List R)), (flushAll H .fixed σ i ρs).2.1[j]? = some ρ' ∧
        (flushAll H .fixed σ i ρs).2.2[j]? = some out ∧ Flushed H t0 σ.base (adv H σ ms).past ρ ρ' out
  | [], σ, _, _, _ => ⟨[], by simp [flushAll, adv_nil], rfl, rfl, by simp⟩
  | ρ :: ρs, σ, i, h, hok => by
    obtain ⟨ms, h1, h2⟩ := flushOne_fixed L h i ρ (hok ρ List.mem_cons_self)
    obtain ⟨ms', k1, k2, k3, k4⟩ := flushAll_fixed L ρs (adv H σ ms) (i + 1) (h.adv ms)
      (fun ρ' hρ' hr => ⟨(hok ρ' (List.mem_cons_of_mem _ hρ') hr).1,
        fun r hr' => ((hok ρ' (List.mem_cons_of_mem _ hρ') hr).2 r hr').mono (ms.map .read)⟩)
    have hp : (adv H σ (ms ++ ms')).past = (adv H σ ms).past ++ ms'.map .read := by rw [← adv_adv]; rfl
    simp only [flushAll, h1]
    refine ⟨ms ++ ms', by rw [k1, adv_adv], by simp [k2], by simp [k3], ?_⟩
    intro j ρ' hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
      subst hj
      refine ⟨_, _, rfl, rfl, ⟨h2.live, h2.reads, fun hr => ⟨(h2.ok hr).1, fun r hr' => ?_⟩, h2.runs, h2.clean, h2.vals⟩⟩
      rw [hp]; exact ((h2.ok hr).2 r hr').mono _
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ⊢
      obtain ⟨ρ'', out, e1, e2, f⟩ := k4 j ρ' hj
      refine ⟨ρ'', out, e1, e2, ⟨f.live, f.reads, ?_, f.runs.trans (Due.reads σ ms ρ'), fun hl => ⟨(f.clean hl).1, fun r hr hn => ?_⟩, f.vals⟩⟩
      · rw [← adv_adv]; exact f.ok
      · exact (f.clean hl).2 r hr ((notified_reads H.toOracle ms σ.base r.dep).mpr hn)

/-! ### Programs -/

/-- The invariant of a program over a date created with the time value `t0`. -/
structure WInv (H : Host T R M A N X) (t0 : T) (w : W T R M A X) : Prop where
  d : DInv H t0 w.d
  rxs : ∀ ρ ∈ w.rxs, RxOk H t0 w.d.past ρ

theorem RxOk.mono {H : Host T R M A N X} {t0 : T} {past : List (Op T M)} {ρ : Rx R M A} (h : RxOk H t0 past ρ)
    (os : List (Op T M)) : RxOk H t0 (past ++ os) ρ :=
  fun hr => ⟨(h hr).1, fun r hr' => ((h hr).2 r hr').mono os⟩

theorem flushAll_mem {H : Host T R M A N X} (L : HLaws H) {t0 : T} {w : W T R M A X} (hw : WInv H t0 w) :
    ∃ ms, (flushAll H .fixed w.d 0 w.rxs).1 = adv H w.d ms ∧
      ∀ ρ' ∈ (flushAll H .fixed w.d 0 w.rxs).2.1, ∃ ρ out, ρ ∈ w.rxs ∧
        Flushed H t0 w.d.base (adv H w.d ms).past ρ ρ' out := by
  obtain ⟨ms, h1, h2, _, h4⟩ := flushAll_fixed L w.rxs w.d 0 hw.d hw.rxs
  refine ⟨ms, h1, fun ρ' hρ' => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hρ'
  have hlt : j < w.rxs.length := by
    rw [← h2]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨ρ'', out, e1, _, f⟩ := h4 j w.rxs[j] (List.getElem?_eq_getElem hlt)
  rw [hj] at e1; cases e1
  exact ⟨_, out, List.getElem_mem hlt, f⟩

theorem stepW_inv {H : Host T R M A N X} (L : HLaws H) {t0 : T} {w : W T R M A X} (hw : WInv H t0 w) (o : WOp M A N) :
    WInv H t0 (stepW H .fixed w o) := by
  cases o with
  | set n as =>
    simp only [stepW, setW]
    cases H.setter n as w.d.base.time with
    | error x => exact ⟨hw.d, hw.rxs⟩
    | ok p =>
      refine ⟨⟨?_, hw.d.free⟩, fun ρ hρ => (hw.rxs ρ hρ).mono [.write p.1]⟩
      show write H.toOracle w.d.base p.1 = _
      rw [run_append, ← hw.d.hist]; rfl
  | call rd =>
    obtain ⟨ms, h1, _⟩ := doRead_fixed L hw.d ⟨none, none⟩ rd
    simp only [stepW, h1]
    exact ⟨hw.d.adv ms, fun ρ hρ => (hw.rxs ρ hρ).mono _⟩
  | start k reads =>
    refine ⟨hw.d, fun ρ hρ => ?_⟩
    simp only [stepW, List.mem_append, List.mem_singleton] at hρ
    rcases hρ with hρ | rfl
    · exact hw.rxs ρ hρ
    · intro hr; cases hr
  | destroy i =>
    refine ⟨⟨hw.d.hist, hw.d.free⟩, fun ρ hρ => ?_⟩
    simp only [stepW, List.mem_mapIdx] at hρ
    obtain ⟨j, hj, rfl⟩ := hρ
    have := hw.rxs _ (List.getElem_mem hj)
    split
    · exact this
    · exact this
  | flush =>
    obtain ⟨ms, h1, h2⟩ := flushAll_mem L hw
    simp only [stepW]
    refine ⟨by rw [h1]; exact hw.d.adv ms, fun ρ' hρ' => ?_⟩
    obtain ⟨_, _, _, f⟩ := h2 ρ' hρ'
    simp only [h1]; exact f.ok

theorem runW_inv {H : Host T R M A N X} (L : HLaws H) {t0 : T} : ∀ (ops : List (WOp M A N)) {w : W T R M A X},
    WInv H t0 w → WInv H t0 (runW H .fixed w ops)
  | [], _, h => h
  | o :: ops, _, h => runW_inv L ops (stepW_inv L h o)

theorem construct_ok {H : Host T R M A N X} {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (h : construct H true args cre = .ok σ) :
    H.dateOf args = .ok σ.base.time ∧ σ = ⟨create σ.base.time, fun _ => none, cre, [], false, []⟩ := by
  unfold construct at h
  cases hd : H.dateOf args with
  | error x => simp [hd] at h
  | ok t =>
    simp only [Bool.true_eq_false, ite_false, hd, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩

/-- Every program over a date made by the constructor satisfies the invariant. -/
theorem prog_inv {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (h : construct H true args cre = .ok σ) (ops : List (WOp M A N)) :
    WInv H σ.base.time (runW H .fixed (startW σ) ops) := by
  refine runW_inv L ops ⟨⟨?_, ?_⟩, fun _ h => by cases h⟩
  · rw [show (startW σ : W T R M A X).d = σ from rfl, (construct_ok h).2]; rfl
  · intro m; rw [show (startW σ : W T R M A X).d = σ from rfl, (construct_ok h).2]

/-- Under both rules, a call evaluates the derived if no effect was destroyed. -/
theorem callFlat_alive {H : Host T R M A N X} (ru : Rule) (σ : DSt T R M) (hg : σ.gone = []) (a : Agent) (m : M) :
    (callFlat H ru σ a m).1.base = (refresh H.toOracle σ.base m).1 ∧
    (callFlat H ru σ a m).2 = (refresh H.toOracle σ.base m).2 ∧ (callFlat H ru σ a m).1.gone = [] := by
  have hf : frozen σ m = false := by unfold frozen; rw [hg]; cases σ.owner m <;> rfl
  unfold callFlat
  cases σ.base.ders m with
  | none => exact ⟨rfl, rfl, hg⟩
  | some c => simp only [hf]; exact ⟨rfl, rfl, hg⟩

theorem callNo_alive {H : Host T R M A N X} (ru : Rule) (σ : DSt T R M) (hg : σ.gone = []) (a : Agent) (m : M) :
    (callNo H ru σ a m).2 = (refresh H.toOracle σ.base m).2 := by
  have hf : ∀ (e : Agent) (ks : List M) (τ : DSt T R M), τ.gone = [] →
      (ks.foldl (fun s k => (callFlat H ru s e k).1) τ).base = run H.toOracle τ.base (ks.map .read) ∧
      (ks.foldl (fun s k => (callFlat H ru s e k).1) τ).gone = [] := by
    intro e ks
    induction ks with
    | nil => intro τ h; exact ⟨rfl, h⟩
    | cons k ks ih =>
      intro τ h
      obtain ⟨h1, _, h3⟩ := callFlat_alive (H := H) ru τ h e k
      obtain ⟨k1, k2⟩ := ih _ h3
      exact ⟨by simp only [List.foldl_cons, k1, h1]; rfl, by simp only [List.foldl_cons]; exact k2⟩
  unfold callNo
  simp only
  refine ((callFlat_alive ru _ (hf _ _ σ hg).2 a m).2.1).trans ?_
  rw [(hf _ _ σ hg).1, refresh_reads]

/-! ## Theorems -/

/-- **The constructor** (lib.reactivity.date.constructor, sec-sveltedate-constructor). For every list
    of arguments, `new SvelteDate(...values)` throws the exception of `new Date(...values)` if that
    throws; otherwise it creates a date with the same time value, on which every read (a reading
    method with or without arguments, a conversion), made first in any reaction or outside, gives the
    result of the same read of `new Date(...values)`. Without `new` it throws a TypeError. -/
theorem constructor_reads (H : Host T R M A N X) (L : HLaws H) (args : List A) (cre : Option Kind) :
    (∀ x, H.dateOf args = .error x → construct H true args cre = .error x) ∧
    (∀ t, H.dateOf args = .ok t → ∃ σ, construct H true args cre = .ok σ ∧ σ.base.time = t ∧
      ∀ (ru : Rule) (a : Agent) (rd : Rd M A), (doRead H ru σ a [] rd).val = hostRes H t rd) ∧
    construct H false args cre = .error H.typeError := by
  refine ⟨fun x h => by simp [construct, h], fun t h => ⟨⟨create t, fun _ => none, cre, [], false, []⟩, by simp [construct, h], rfl, ?_⟩, by simp [construct]⟩
  intro ru a rd
  have hc : ∀ m, (callNo H ru ⟨create t, fun _ => none, cre, [], false, []⟩ a m).2.val = H.res m t := by
    intro m; rw [callNo_alive ru _ rfl a m]; rfl
  cases rd with
  | meth m => exact hc m
  | args m x => rfl
  | coerce hi =>
    have hp : H.isObj (H.res (order H hi).1 t) = false := first_prim L hi t
    simp only [doRead]
    have hv : (readM H ru ⟨create t, fun _ => none, cre, [], false, []⟩ a [] (.coerce hi) (order H hi).1).val =
        H.res (order H hi).1 t := hc _
    rw [hv, hp]
    simp only [Bool.false_eq_true, ite_false]; exact hv

/-- **The exact re-run condition in a program** (lib.reactivity.date.getter,
    lib.reactivity.date.getter-isolated, lib.reactivity.date.getter-args,
    lib.reactivity.date.getter-read-between, sec-flush). For every program over a new date (any
    writing methods, reads outside reactions, creations and destructions of other reactions, and
    flushes), every reaction that ran and was not destroyed has recorded each of its reads, and the next
    flush runs it again exactly when what one of these reads saw has changed since: `RecChanged`, a
    condition on the writes and on the calls of its method. -/
theorem rerun_exact {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (i : Nat) (ρ : Rx R M A) :
    let w := runW H .fixed (startW σ) ops
    w.rxs[i]? = some ρ → ρ.live = true → ρ.ran = true →
    ρ.recs.map Rec.rd = ρ.reads ∧
    ∃ runs, (runW H .fixed (startW σ) (ops ++ [.flush])).log = w.log ++ [.flush runs] ∧
      ((∃ vs, runs[i]? = some (some vs)) ↔ ∃ r ∈ ρ.recs, RecChanged H σ.base.time w.d.past r) := by
  intro w hi hl hr
  have hw : WInv H σ.base.time w := prog_inv L hc ops
  have hok := hw.rxs ρ (List.mem_of_getElem? hi) hr
  refine ⟨hok.1, (flushAll H .fixed w.d 0 w.rxs).2.2, by simp [runW, List.foldl_append, stepW, w], ?_⟩
  obtain ⟨ms, _, _, _, h4⟩ := flushAll_fixed L w.rxs w.d 0 hw.d hw.rxs
  obtain ⟨ρ', out, _, e2, f⟩ := h4 i ρ hi
  have h1 : (∃ vs, (flushAll H .fixed w.d 0 w.rxs).2.2[i]? = some (some vs)) ↔ out.isSome = true := by
    rw [e2]; cases out <;> simp
  rw [h1, f.runs]
  simp only [Due, hl, hr, Bool.true_eq_false, false_or, true_and]
  constructor
  · rintro ⟨r, hr', hn⟩; rw [hw.d.hist] at hn; exact ⟨r, hr', (rec_exact L (hok.2 r hr')).mp hn⟩
  · rintro ⟨r, hr', hn⟩; refine ⟨r, hr', ?_⟩; rw [hw.d.hist]; exact (rec_exact L (hok.2 r hr')).mpr hn

/-- For a read whose current result is IsStrictlyEqual to what it saw, `RecChanged` means a call of its
    method in between, made while the result differed. -/
theorem recChanged_between {H : Host T R M A N X} (L : HLaws H) {t0 : T} {past : List (Op T M)} {r : Rec R M A} {m : M}
    (h : RecOk H t0 past r) (hm : target H r.rd = some m)
    (hnet : H.seqR r.val (H.res m (timeOf t0 past)) = true) :
    RecChanged H t0 past r ↔
      ∃ os1 os2, past.drop r.pre = os1 ++ .read m :: os2 ∧
        H.seqR r.val (H.res m (timeOf t0 (past.take r.pre ++ os1))) = false := by
  have htime : ∀ os, timeOf t0 (past.take r.pre ++ os) = timeOf (timeOf t0 (past.take r.pre)) os := by
    intro os
    have e := run_time H.toOracle (create t0 : St T R M) (past.take r.pre ++ os)
    rw [run_append, run_time, run_time] at e
    exact e.symm
  have hxx : H.seqR r.val r.val = true := L.trans _ _ _ hnet (L.symm _ _ hnet)
  -- the read saw the result of the host at that moment
  have hx : H.seqR r.val (H.res m (timeOf t0 (past.take r.pre))) = true := by
    obtain ⟨_, h2⟩ := h
    have hg : Good H.toOracle (run H.toOracle (create t0 : St T R M) (past.take r.pre)) :=
      good_run _ L.timeId _ _ (good_create _ t0)
    have ht : (run H.toOracle (create t0 : St T R M) (past.take r.pre)).time = timeOf t0 (past.take r.pre) := run_time _ _ _
    cases hd : r.dep with
    | time n => rw [hd, hm] at h2; exact absurd h2.1 (by simp)
    | der m' n =>
      rw [hd] at h2
      obtain ⟨hm', c, hc, _, hval, hseen⟩ := h2
      rw [hm] at hm'; cases hm'
      have := (hg.2 m c hc).2 hseen
      rw [ht, hval] at this
      rcases this with e | e
      · rw [← e]; exact hxx
      · exact e
  have hfin : timeOf (timeOf t0 (past.take r.pre)) (past.drop r.pre) = timeOf t0 past := by
    rw [← htime, List.take_append_drop]
  unfold RecChanged
  rw [hm]
  show Changed _ _ _ ↔ _
  rw [changed_callDiffers L.toLaws m r.val _ _ _ false hxx (fun _ => hx), callDiffers_snoc, callDiffers_iff, hfin, hnet]
  simp [htime]

/-- **A call between the writes, in a program** (lib.reactivity.date.getter-read-between). For every
    program over a new date and every reaction that ran, was not destroyed and called only reading
    methods without arguments (or converted the date): when the writes and calls made since leave each
    result as the reaction saw it, the next flush runs the reaction again exactly when one of its
    methods was called, by any code, inside or outside a reaction, at a moment when its result
    differed from what the reaction saw. -/
theorem rerun_read_between {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (i : Nat) (ρ : Rx R M A) :
    let w := runW H .fixed (startW σ) ops
    w.rxs[i]? = some ρ → ρ.live = true → ρ.ran = true →
    (∀ r ∈ ρ.recs, ∃ m, target H r.rd = some m ∧ H.seqR r.val (H.res m w.d.base.time) = true) →
    ∃ runs, (runW H .fixed (startW σ) (ops ++ [.flush])).log = w.log ++ [.flush runs] ∧
      ((∃ vs, runs[i]? = some (some vs)) ↔
        ∃ r ∈ ρ.recs, ∃ m, target H r.rd = some m ∧ ∃ os1 os2, w.d.past.drop r.pre = os1 ++ .read m :: os2 ∧
          H.seqR r.val (H.res m (timeOf σ.base.time (w.d.past.take r.pre ++ os1))) = false) := by
  intro w hi hl hr hnet
  obtain ⟨_, runs, h1, h2⟩ := rerun_exact L hc ops i ρ hi hl hr
  refine ⟨runs, h1, h2.trans ?_⟩
  have hw : WInv H σ.base.time w := prog_inv L hc ops
  have hok := hw.rxs ρ (List.mem_of_getElem? hi) hr
  have ht : w.d.base.time = timeOf σ.base.time w.d.past := by rw [hw.d.hist, run_time]; rfl
  constructor
  · rintro ⟨r, hr', h⟩
    obtain ⟨m, hm, hn⟩ := hnet r hr'
    rw [ht] at hn
    exact ⟨r, hr', m, hm, (recChanged_between L (hok.2 r hr') hm hn).mp h⟩
  · rintro ⟨r, hr', m, hm, h⟩
    obtain ⟨m', hm', hn⟩ := hnet r hr'
    rw [hm] at hm'; cases hm'
    rw [ht] at hn
    exact ⟨r, hr', (recChanged_between L (hok.2 r hr') hm hn).mpr h⟩

/-- **Every reader observes every write** (lib.reactivity.date.shared, sec-sveltedate-reading). For
    every program over a new date, after a flush every reaction that was not destroyed has run, and the
    last result it saw of each of its reads is the result of the same read of a plain `Date` with the
    current time value, or IsStrictlyEqual to it. This holds whichever reaction, effect or derived,
    first called the method, also when that reaction was destroyed, and wherever the date was created
    (`cre`). -/
theorem shared_fresh {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) :
    let w := runW H .fixed (startW σ) (ops ++ [.flush])
    ∀ ρ ∈ w.rxs, ρ.live = true → ρ.ran = true ∧ ρ.recs.map Rec.rd = ρ.reads ∧
      ∀ r ∈ ρ.recs, Fresh H w.d.base.time r.rd r.val := by
  intro w ρ' hρ' hl
  have hw0 : WInv H σ.base.time (runW H .fixed (startW σ) ops) := prog_inv L hc ops
  have hw : WInv H σ.base.time w := prog_inv L hc (ops ++ [.flush])
  have e : w = stepW H .fixed (runW H .fixed (startW σ) ops) .flush := by simp [w, runW, List.foldl_append]
  obtain ⟨ms, h1, h2⟩ := flushAll_mem L hw0
  have hρ0 := hρ'
  rw [e] at hρ'
  obtain ⟨ρ, out, _, f⟩ := h2 ρ' hρ'
  have ⟨hr, hcl⟩ := f.clean (f.live ▸ hl)
  have hok := hw.rxs ρ' hρ0 hr
  refine ⟨hr, hok.1, fun r hr' => ?_⟩
  have hb : w.d.base = (adv H (runW H .fixed (startW σ) ops).d ms).base := by
    rw [e]; show (flushAll H .fixed _ 0 _).1.base = _; rw [h1]
  have hn : ¬ notified H.toOracle w.d.base r.dep := by
    rw [hb]; intro hn; exact hcl r hr' ((notified_reads H.toOracle ms _ r.dep).mp hn)
  rw [hw.d.hist] at hn ⊢
  exact rec_fresh L (hok.2 r hr') hn

/-- The deriveds of the reading methods never go inert (sec-executederived step 2,
    lib.reactivity.date.shared): no program over a new date emits a `derived_inert` warning because of
    them. -/
theorem shared_not_inert {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) :
    (runW H .fixed (startW σ : W T R M A X) ops).d.inert = false := by
  have step : ∀ (o : WOp M A N) (w : W T R M A X), WInv H σ.base.time w → (stepW H .fixed w o).d.inert = w.d.inert := by
    intro o w hw
    cases o with
    | set n as => simp only [stepW, setW]; cases H.setter n as w.d.base.time <;> rfl
    | call rd => obtain ⟨ms, h1, _⟩ := doRead_fixed L hw.d ⟨none, none⟩ rd; simp only [stepW, h1]; rfl
    | start k reads => rfl
    | destroy i => rfl
    | flush => obtain ⟨ms, h1, _⟩ := flushAll_mem L hw; simp only [stepW, h1]; rfl
  have all : ∀ (ops : List (WOp M A N)) (w : W T R M A X), WInv H σ.base.time w →
      (runW H .fixed w ops).d.inert = w.d.inert := by
    intro ops
    induction ops with
    | nil => intro w _; rfl
    | cons o ops ih => intro w hw; exact (ih _ (stepW_inv L hw o)).trans (step o w hw)
  rw [all ops (startW σ) (prog_inv L hc [])]
  show σ.inert = false
  rw [(construct_ok hc).2]

/-- The same for a read outside every reaction, at any moment of a program: it gives the result of the
    same read of a plain `Date` with the current time value, or a value IsStrictlyEqual to it
    (lib.reactivity.date.shared, lib.reactivity.builtins.untracked). -/
theorem shared_call {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (rd : Rd M A) :
    ∃ v, (runW H .fixed (startW σ) (ops ++ [.call rd])).log =
        (runW H .fixed (startW σ : W T R M A X) ops).log ++ [.call v] ∧
      Fresh H (runW H .fixed (startW σ : W T R M A X) ops).d.base.time rd v := by
  have hw : WInv H σ.base.time (runW H .fixed (startW σ) ops) := prog_inv L hc ops
  obtain ⟨ms, _, _, h3, _⟩ := doRead_fixed L hw.d ⟨none, none⟩ rd
  exact ⟨_, by simp [runW, List.foldl_append, stepW], h3⟩

/-- **A conversion to a primitive reads the date** (lib.reactivity.date.coercion). At any moment of a
    program, a conversion with a hint gives, in a reaction or outside, the result of `valueOf`
    (`number`) or `toString` (`string` and `default`) of a plain `Date` with the current time value, or
    a value IsStrictlyEqual to it; and in a reaction it records exactly one dependency, the derived of
    that method, at its current version. -/
theorem coercion_result {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (h : Hint) (a : Agent) :
    let d := (runW H .fixed (startW σ : W T R M A X) ops).d
    let m := if h = .number then H.mVal else H.mStr
    let o := doRead H .fixed d a [] (.coerce h)
    (o.val = H.res m d.base.time ∨ H.seqR o.val (H.res m d.base.time) = true) ∧
    (a.ar.isSome = true → ∃ r : Rec R M A, o.recs = [r] ∧ r.val = o.val ∧ r.dep = .der m (refresh H.toOracle d.base m).2.ver) := by
  intro d m o
  have hm : (order H h).1 = m := by cases h <;> rfl
  have hw : WInv H σ.base.time (runW H .fixed (startW σ) ops) := prog_inv L hc ops
  obtain ⟨ms, _, _, h3, r, hr1, hr2, _, _, hr4⟩ := doRead_fixed L hw.d a (.coerce h)
  refine ⟨by have := h3; unfold Fresh hostRes at this; simp only [hm] at this; exact this, fun ha => ⟨r, by simp only [o, d]; rw [hr4, ite_eq_left ha], hr2, ?_⟩⟩
  -- the record is the one of the first method
  obtain ⟨_, _, _, r', _, _, _, _, k4⟩ := readM_fixed (H := H) hw.d a (rd := .coerce h) (m := (order H h).1) rfl
  have hv : ∃ t, (refresh H.toOracle d.base (order H h).1).2.val = H.res (order H h).1 t := by
    refine ders_val H.toOracle (d.past ++ [.read (order H h).1]) (create σ.base.time) (fun _ _ hc => by simp [create] at hc) _ _ ?_
    rw [run_append, ← hw.d.hist]; exact (refresh_cell H.toOracle d.base _).1
  obtain ⟨t, ht⟩ := hv
  have hcn := callNo_fixed (H := H) hw.d.free a (order H h).1
  have hd : doRead H .fixed d a [] (.coerce h) = readM H .fixed d a [] (.coerce h) (order H h).1 := by
    have hp : H.isObj (readM H .fixed d a [] (.coerce h) (order H h).1).val = false := by
      show H.isObj (callNo H .fixed d a (order H h).1).2.val = false
      rw [hcn]; simp only; rw [ht]; exact first_prim L h t
    simp [doRead, hp]
  have hrec : [r] = (readM H .fixed d a [] (.coerce h) (order H h).1).recs := by
    rw [← hd, hr4, ite_eq_left ha]
  simp only [readM, ownsIt_fixed, ha] at hrec
  rw [hcn] at hrec
  simp at hrec
  rw [hrec, ← hm]

/-- **A reaction that converts the date re-runs with the method that the conversion calls**
    (lib.reactivity.date.coercion). For every program over a new date and every reaction that ran, was
    not destroyed and whose only read is a conversion with a hint: the next flush runs it again exactly
    when the result of `valueOf` (`number`) or `toString` (`string`, `default`) changed after the
    conversion; in particular, when the current result is not IsStrictlyEqual to what it saw. -/
theorem coercion_rerun {H : Host T R M A N X} (L : HLaws H) {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (i : Nat) (ρ : Rx R M A) (h : Hint) :
    let w := runW H .fixed (startW σ) ops
    let m := if h = .number then H.mVal else H.mStr
    w.rxs[i]? = some ρ → ρ.live = true → ρ.ran = true → ρ.reads = [.coerce h] →
    ∃ r runs, ρ.recs = [r] ∧ (runW H .fixed (startW σ) (ops ++ [.flush])).log = w.log ++ [.flush runs] ∧
      ((∃ vs, runs[i]? = some (some vs)) ↔
        Changed H.seqR r.val (evals H.toOracle m (timeOf σ.base.time (w.d.past.take r.pre)) false
          (w.d.past.drop r.pre ++ [.read m]))) ∧
      (r.val ≠ H.res m w.d.base.time → H.seqR r.val (H.res m w.d.base.time) = false →
        ∃ vs, runs[i]? = some (some vs)) := by
  intro w m hi hl hr hrds
  have hm : (order H h).1 = m := by cases h <;> rfl
  obtain ⟨h0, runs, h1, h2⟩ := rerun_exact L hc ops i ρ hi hl hr
  rw [hrds] at h0
  obtain ⟨r, hr1, hr2⟩ : ∃ r, ρ.recs = [r] ∧ r.rd = .coerce h := by
    obtain ⟨r, hq, hrd⟩ := List.map_eq_singleton_iff.mp h0
    exact ⟨r, hq, hrd⟩
  have hw : WInv H σ.base.time w := prog_inv L hc ops
  have hok := (hw.rxs ρ (List.mem_of_getElem? hi) hr).2 r (by rw [hr1]; exact List.mem_cons_self)
  have ht : target H r.rd = some m := by rw [hr2]; simp [target, hm]
  have h3 : (∃ vs, runs[i]? = some (some vs)) ↔ RecChanged H σ.base.time w.d.past r := by rw [h2, hr1]; simp [w]
  refine ⟨r, runs, hr1, h1, ?_, fun hne hns => ?_⟩
  · rw [h3]; unfold RecChanged; rw [ht]
  · rw [h3, ← rec_exact L hok]
    apply Classical.byContradiction; intro hn
    have := rec_fresh L hok hn
    rw [← hw.d.hist] at this
    unfold Fresh at this
    rw [hostRes_target ht] at this
    rcases this with e | e
    · exact hne e
    · rw [e] at hns; cases hns

/-- **A writing method returns the new time value** (lib.reactivity.date.setter-returns,
    sec-sveltedate-writing). At any moment of a program, a writing method called with any arguments
    throws the exception of the built-in method, and then changes nothing; or it returns the result
    `r` of the built-in method called with the same arguments on a `Date` with the same time value,
    and the date has the time value `t'` that the built-in method leaves. When the built-in methods
    return the new time value (`hret`, ECMA-262: each writing method returns the value it stores in
    [[DateValue]], which `getTime` returns), `getTime()` called right after it gives `r` itself, or a
    value IsStrictlyEqual to `r`. -/
theorem setter_returns {H : Host T R M A N X} (L : HLaws H)
    (hret : ∀ n as t t' r, H.setter n as t = .ok (t', r) → r = H.res H.mTime t')
    {args : List A} {cre : Option Kind} {σ : DSt T R M}
    (hc : construct H true args cre = .ok σ) (ops : List (WOp M A N)) (n : N) (as : List A) :
    let w := runW H .fixed (startW σ : W T R M A X) ops
    let w' := runW H .fixed (startW σ : W T R M A X) (ops ++ [.set n as])
    (∀ x, H.setter n as w.d.base.time = .error x → w' = { w with log := w.log ++ [.throws x] }) ∧
    (∀ t' r, H.setter n as w.d.base.time = .ok (t', r) →
      w'.log = w.log ++ [.ret r] ∧ w'.d.base.time = t' ∧
      ∃ v, (runW H .fixed (startW σ : W T R M A X) (ops ++ [.set n as] ++ [.call (.meth H.mTime)])).log =
          w'.log ++ [.call v] ∧ (v = r ∨ H.seqR v r = true)) := by
  intro w w'
  have e : w' = stepW H .fixed w (.set n as) := by simp [w, w', runW, List.foldl_append]
  refine ⟨fun x hx => by rw [e]; simp [stepW, setW, hx], fun t' r hx => ?_⟩
  have h1 : w'.log = w.log ++ [.ret r] := by rw [e]; simp [stepW, setW, hx]
  have h2 : w'.d.base.time = t' := by
    rw [e]; simp only [stepW, setW, hx]; unfold write; split <;> rfl
  obtain ⟨v, h3, h4⟩ := shared_call L hc (ops ++ [.set n as]) (.meth H.mTime)
  refine ⟨h1, h2, v, h3, ?_⟩
  have h2' : (runW H .fixed (startW σ : W T R M A X) (ops ++ [.set n as])).d.base.time = t' := h2
  rw [h2'] at h4
  rw [hret n as _ t' r hx]; exact h4

end Pkg20StdlibReactivity05
end SvelteStdlib
