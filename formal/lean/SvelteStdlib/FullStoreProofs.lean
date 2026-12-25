/-
  Annex D (SvelteStdlib, area "full"): the theorems on invalidate callbacks, derived stores whose
  callback sets the value, and `toStore` (SvelteStdlib/FullStore.lean).
-/
import SvelteStdlib.FullStore

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullStore

variable {V : Type} [DecidableEq V]

/-! ### Invalidate callbacks -/

/-- The ids of the invalidate calls of a log. -/
def invIds : List (Ev V) → List Nat
  | [] => []
  | .inv i :: l => i :: invIds l
  | .run _ _ :: l => invIds l

theorem invIds_append (a b : List (Ev V)) : invIds (a ++ b) = invIds a ++ invIds b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [invIds, ih]

/-- A call that step 6 of StoreSet may append besides the invalidate calls: the run call of a
    subscription made by an invalidate callback (StoreSubscribe step 5, sec-storesubscribe), with
    an id at least `n` (the subscription is new) and the store's value `v`. -/
def InitRun (n : Nat) (v : V) : Ev V → Prop
  | .inv _ => True
  | .run i x => x = v ∧ n ≤ i

theorem InitRun.mono {n m : Nat} {v : V} {e : Ev V} (h : InitRun m v e) (hnm : n ≤ m) : InitRun n v e := by
  cases e with
  | inv _ => trivial
  | run i x => exact ⟨h.1, Nat.le_trans hnm h.2⟩

/-- The actions of an invalidate callback (unsubscribe, subscribe) call no invalidate callback,
    keep the value, and append only the run calls of the new subscriptions (sec-storesubscribe
    step 5). -/
theorem doActs_log (σ : WS V) (as : List IAct) :
    ∃ A, (doActs σ as).log = σ.log ++ A ∧ invIds A = [] ∧ (∀ e ∈ A, InitRun σ.next σ.value e) ∧
      (doActs σ as).value = σ.value ∧ σ.next ≤ (doActs σ as).next := by
  induction as generalizing σ with
  | nil => exact ⟨[], by simp [doActs], rfl, by simp, rfl, Nat.le_refl _⟩
  | cons a as ih =>
    cases a with
    | unsub j =>
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := ih (unsubscribe σ j)
      exact ⟨A, by simpa [doActs, unsubscribe] using h1, h2, h3, h4, h5⟩
    | sub =>
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := ih (subscribe σ [])
      simp only [subscribe] at h1 h3 h4 h5
      refine ⟨[.run σ.next σ.value] ++ A, by simp [doActs, subscribe] at h1 ⊢; exact h1, ?_, ?_, ?_, ?_⟩
      · simp [invIds_append, invIds, h2]
      · intro e he
        simp only [List.singleton_append, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨rfl, Nat.le_refl _⟩
        · exact (h3 e he).mono (Nat.le_succ _)
      · simpa [doActs, subscribe] using h4
      · have : σ.next + 1 ≤ (doActs (subscribe σ []) as).next := by simpa [subscribe] using h5
        simp only [doActs]; omega

/-- Step 6 of StoreSet appends to the log the invalidate calls (and the run calls of the
    subscriptions that invalidate callbacks make), and queues one notification with the store's
    value for each invalidate call, in the same order; the ids of the invalidate calls are
    increasing and greater than the last record visited before. -/
theorem visit_log (fuel : Nat) (last : Option Nat) (σ : WS V) (q : List (Nat × V)) :
    ∃ A Q, (visit fuel last (σ, q)).1.log = σ.log ++ A ∧ (visit fuel last (σ, q)).2 = q ++ Q ∧
      (invIds A).Pairwise (· < ·) ∧ (∀ i ∈ invIds A, match last with | none => True | some l => l < i) ∧
      Q.map Prod.fst = invIds A ∧ (∀ p ∈ Q, p.2 = σ.value) ∧ (∀ e ∈ A, InitRun σ.next σ.value e) ∧
      (visit fuel last (σ, q)).1.value = σ.value ∧ σ.next ≤ (visit fuel last (σ, q)).1.next := by
  induction fuel generalizing last σ q with
  | zero =>
    exact ⟨[], [], by simp [visit], by simp [visit], List.Pairwise.nil, fun i hi => by simp [invIds] at hi,
      rfl, by simp, by simp, rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    simp only [visit]
    split
    · exact ⟨[], [], by simp, by simp, List.Pairwise.nil, fun i hi => by simp [invIds] at hi,
        rfl, by simp, by simp, rfl, Nat.le_refl _⟩
    · rename_i id acts hf
      have hp := List.find?_some hf
      obtain ⟨B, hB, hBi, hBr, hBv, hBn⟩ := doActs_log { σ with log := σ.log ++ [.inv id] } acts
      simp only at hBr hBv hBn
      obtain ⟨A, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih (some id) (doActs { σ with log := σ.log ++ [.inv id] } acts)
        (q ++ [(id, (doActs { σ with log := σ.log ++ [.inv id] } acts).value)])
      rw [hBv] at h6 h7
      refine ⟨[.inv id] ++ B ++ A, [(id, σ.value)] ++ Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h8.trans hBv, Nat.le_trans hBn h9⟩
      · rw [h1, hB]; simp
      · rw [h2, hBv]; simp
      · simp only [invIds_append, invIds, hBi, List.nil_append, List.singleton_append]
        refine List.Pairwise.cons ?_ h3
        intro a ha; simpa using h4 a ha
      · simp only [invIds_append, invIds, hBi, List.nil_append, List.singleton_append, List.mem_cons]
        intro i hi
        rcases hi with rfl | hi
        · cases last <;> simp_all
        · have := h4 i hi
          cases last with
          | none => trivial
          | some l => simp at hp this ⊢; omega
      · simp [invIds_append, invIds, hBi, h5]
      · intro p hp'
        simp only [List.singleton_append, List.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · rfl
        · exact h6 p hp'
      · intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (rfl | he) | he
        · trivial
        · exact hBr e he
        · exact (h7 e he).mono hBn

/-- lib.store.writable.invalidate (and the at-most-once half of lib.store.queue.snapshot): a `set`
    that changes the value of a store with subscribers appends to the log a part A, then a part
    made only of the run calls of step 7, and nothing else. A begins with the invalidate callback
    of the first subscriber, holds every invalidate call of the `set`, in increasing subscription
    order and each record at most once, and its only other calls are the run calls of
    subscriptions made by invalidate callbacks (new ids, the new value; StoreSubscribe step 5).
    Step 7 then calls one run callback for each invalidate call, in the same order, each with the
    new value: so every invalidate callback is called before every run callback of step 7. -/
theorem invalidate_first (σ : WS V) (v : V) (hv : σ.value ≠ v) (hs : σ.subs ≠ []) :
    ∃ (A : List (Ev V)) (Q : List (Nat × V)), (storeSet σ v).log = σ.log ++ A ++ Q.map (fun p => Ev.run p.1 p.2) ∧
      (invIds A).Pairwise (· < ·) ∧ Q.map Prod.fst = invIds A ∧ (∀ p ∈ Q, p.2 = v) ∧
      (∀ e ∈ A, InitRun σ.next v e) ∧ A.head? = σ.subs.head?.map (fun r => Ev.inv r.1) := by
  obtain ⟨value, subs, next, log⟩ := σ
  obtain ⟨⟨id0, acts0⟩, rs, rfl⟩ : ∃ r rs, subs = r :: rs := by
    cases subs with
    | nil => exact absurd rfl hs
    | cons r rs => exact ⟨r, rs, rfl⟩
  simp only at hv ⊢
  have hb : (value == v) = false := by simp [hv]
  simp only [storeSet, hb, Bool.not_false, ite_false, Bool.false_eq_true, reduceCtorEq]
  simp only [visit, List.find?_cons_of_pos, List.nil_append]
  obtain ⟨B, hB, hBi, hBr, hBv, hBn⟩ :=
    doActs_log ({ value := v, subs := (id0, acts0) :: rs, next := next, log := log ++ [.inv id0] } : WS V) acts0
  simp only at hBr hBv hBn hB
  obtain ⟨A, Q, h1, h2, h3, h4, h5, h6, h7, _, _⟩ :=
    visit_log (((id0, acts0) :: rs).length + (((id0, acts0) :: rs).map (fun r => r.2.length)).sum) (some id0)
      (doActs ({ value := v, subs := (id0, acts0) :: rs, next := next, log := log ++ [.inv id0] } : WS V) acts0)
      [(id0, (doActs ({ value := v, subs := (id0, acts0) :: rs, next := next, log := log ++ [.inv id0] } : WS V) acts0).value)]
  rw [hBv] at h6 h7
  refine ⟨[.inv id0] ++ B ++ A, [(id0, v)] ++ Q, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · rw [h1, h2, hB, hBv]; simp
  · simp only [invIds_append, invIds, hBi, List.nil_append, List.singleton_append]
    refine List.Pairwise.cons ?_ h3
    intro a ha; simpa using h4 a ha
  · simp [invIds_append, invIds, hBi, h5]
  · intro p hp'
    simp only [List.singleton_append, List.mem_cons] at hp'
    rcases hp' with rfl | hp'
    · rfl
    · exact h6 p hp'
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (rfl | he) | he
    · trivial
    · exact hBr e he
    · exact (h7 e he).mono hBn

/-- The program of lib.store.writable.invalidate-unsubscribe and invalidate-subscribe: subscriber
    0 unsubscribes subscriber 1 and subscribes a new subscriber 3 from its invalidate callback;
    `set(1)` invalidates 0, 2 and 3 (not 1, removed before it was visited), the new subscriber 3
    receives 1 from its own `subscribe` and again from the delivery, and 1 is not notified. -/
theorem invalidate_example :
    (storeSet ({ value := 0, subs := [(0, [.unsub 1, .sub]), (1, []), (2, [])], next := 3, log := [] } : WS Nat) 1).log =
      [.inv 0, .run 3 1, .inv 2, .inv 3, .run 0 1, .run 2 1, .run 3 1] := by
  decide

/-! ### Derived stores whose callback sets the value -/

/-- The invariant: a stopped store has no subscribers and no cleanup; a started store has
    subscribers and the cleanup returned by its last call of `fn`. -/
structure DInv (c : DCfg V) (σ : DS V) : Prop where
  stopped : σ.started = false → σ.n = 0 ∧ σ.hasCleanup = false
  running : σ.started = true → 0 < σ.n ∧ σ.hasCleanup = c.cleanup

def countFn : List (DEv V) → Nat
  | [] => 0
  | .fn _ :: l => countFn l + 1
  | _ :: l => countFn l

def countCleanup : List (DEv V) → Nat
  | [] => 0
  | .cleanup :: l => countCleanup l + 1
  | _ :: l => countCleanup l

theorem countFn_append (a b : List (DEv V)) : countFn (a ++ b) = countFn a + countFn b := by
  induction a with
  | nil => simp [countFn]
  | cons e a ih => cases e <;> simp [countFn, ih] <;> omega

theorem countCleanup_append (a b : List (DEv V)) : countCleanup (a ++ b) = countCleanup a + countCleanup b := by
  induction a with
  | nil => simp [countCleanup]
  | cons e a ih => cases e <;> simp [countCleanup, ih] <;> omega

theorem countFn_replicate (n : Nat) (v : V) : countFn (List.replicate n (DEv.run v)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countFn, ih]

theorem countCleanup_replicate (n : Nat) (v : V) : countCleanup (List.replicate n (DEv.run v)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, countCleanup, ih]

/-- The counting invariant of lib.store.derived.cleanup: every call of `fn` whose cleanup is a
    function is followed by exactly one call of that cleanup, before the next call of `fn` or when
    the store stops, except the last one while the store is started. -/
structure CInv (c : DCfg V) (σ : DS V) : Prop where
  inv : DInv c σ
  cnt : countCleanup σ.log + (if σ.hasCleanup then 1 else 0) = (if c.cleanup then countFn σ.log else 0)

theorem sync_log (c : DCfg V) (σ : DS V) :
    ∃ R, (sync c σ).log = σ.log ++ (if σ.hasCleanup then [DEv.cleanup] else []) ++ [DEv.fn σ.a] ++ R ∧
      countFn R = 0 ∧ countCleanup R = 0 ∧
      (sync c σ).hasCleanup = c.cleanup ∧ (sync c σ).n = σ.n ∧ (sync c σ).started = σ.started ∧
      (sync c σ).a = σ.a := by
  unfold sync
  cases hc : σ.hasCleanup <;> cases hs : c.setNow σ.a with
  | none =>
    refine ⟨[], ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hs]
  | some v =>
    by_cases hd : σ.d = v
    · refine ⟨[], ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [hs, hd]
    · refine ⟨List.replicate σ.n (DEv.run v), ?_, countFn_replicate _ _, countCleanup_replicate _ _, ?_, ?_, ?_, ?_⟩ <;>
        simp [hs, hd]

theorem sync_counts (c : DCfg V) (σ : DS V) :
    countFn (sync c σ).log = countFn σ.log + 1 ∧
      countCleanup (sync c σ).log = countCleanup σ.log + (if σ.hasCleanup then 1 else 0) ∧
      (sync c σ).hasCleanup = c.cleanup ∧ (sync c σ).n = σ.n ∧ (sync c σ).started = σ.started := by
  obtain ⟨R, h1, h2, h3, h4, h5, h6, _⟩ := sync_log c σ
  refine ⟨?_, ?_, h4, h5, h6⟩
  · rw [h1]; cases σ.hasCleanup <;> simp [countFn_append, countFn, h2]
  · rw [h1]; cases σ.hasCleanup <;> simp [countCleanup_append, countCleanup, h3]

theorem cinv_step (c : DCfg V) (σ : DS V) (h : CInv c σ) (o : DOp V) : CInv c (dstep c σ o) := by
  obtain ⟨⟨hs0, hs1⟩, hcnt⟩ := h
  cases o with
  | sub =>
    simp only [dstep, dsub]
    by_cases hn : σ.n = 0
    · have hst : σ.started = false := by
        cases h' : σ.started
        · rfl
        · have := (hs1 h').1; omega
      have hcl := (hs0 hst).2
      simp only [hn, ↓reduceIte]
      obtain ⟨f1, f2, f3, f4, f5⟩ := sync_counts c ⟨σ.a, σ.d, 0, true, σ.hasCleanup, σ.log⟩
      simp only at f1 f2 f3 f4 f5
      constructor
      · constructor
        · intro h; simp only [f5] at h; cases h
        · intro _; exact ⟨Nat.succ_pos _, f3⟩
      · simp only [countFn_append, countCleanup_append, countFn, countCleanup, f1, f2, f3, hcl]
        simp only [hcl] at hcnt
        cases hcc : c.cleanup <;> simp_all
    · simp only [hn, ite_false]
      constructor
      · constructor
        · intro h; exact absurd (hs0 h).1 hn
        · intro h; exact ⟨Nat.succ_pos _, (hs1 h).2⟩
      · simp only [countFn_append, countCleanup_append, countFn, countCleanup]
        simpa using hcnt
  | unsub =>
    simp only [dstep, dunsub]
    by_cases hn : σ.n = 0
    · simp only [hn, ite_true]; exact ⟨⟨hs0, hs1⟩, hcnt⟩
    · by_cases h1 : σ.n = 1
      · have hst : σ.started = true := by
          cases h' : σ.started
          · have := (hs0 h').1; omega
          · rfl
        have hcl := (hs1 hst).2
        simp only [hn, h1, ite_true, ite_false]
        constructor
        · constructor
          · intro _; exact ⟨rfl, rfl⟩
          · intro h; cases h
        · show countCleanup (if σ.hasCleanup = true then σ.log ++ [DEv.cleanup] else σ.log) + 0 =
            (if c.cleanup = true then countFn (if σ.hasCleanup = true then σ.log ++ [DEv.cleanup] else σ.log) else 0)
          rw [hcl] at hcnt ⊢
          cases hcc : c.cleanup
          · simp_all
          · simp only [hcc, ite_true] at hcnt ⊢
            simp [countCleanup_append, countCleanup, countFn_append, countFn]; omega
      · simp only [hn, h1, ite_false]
        constructor
        · constructor
          · intro h; exact absurd (hs0 h).1 hn
          · intro h; refine ⟨?_, (hs1 h).2⟩; show 0 < σ.n - 1; omega
        · exact hcnt
  | set x =>
    simp only [dstep, dset]
    split
    · exact ⟨⟨hs0, hs1⟩, hcnt⟩
    · split
      · rename_i _ hst
        obtain ⟨f1, f2, f3, f4, f5⟩ := sync_counts c { σ with a := x }
        simp only at f1 f2 f3 f4 f5
        have hcl := (hs1 hst).2
        constructor
        · constructor
          · intro h; rw [f5] at h; rw [hst] at h; cases h
          · intro _; exact ⟨by rw [f4]; exact (hs1 hst).1, f3⟩
        · rw [f1, f2, f3, hcl]
          rw [hcl] at hcnt
          cases hcc : c.cleanup <;> simp_all <;> omega
      · exact ⟨⟨fun h => hs0 h, fun h => by simp_all⟩, hcnt⟩

/-- lib.store.derived.cleanup: from a new derived store, after any subscriptions, unsubscriptions
    and writes of its dependency, the number of calls of the cleanup plus one while the store is
    started with a cleanup is the number of calls of `fn` when `fn` returns a function, and 0
    otherwise. -/
theorem cleanup_count (c : DCfg V) (a0 init : V) (os : List (DOp V)) :
    countCleanup (drun c (dinit a0 init) os).log + (if (drun c (dinit a0 init) os).hasCleanup then 1 else 0) =
      (if c.cleanup then countFn (drun c (dinit a0 init) os).log else 0) := by
  suffices ∀ σ, CInv c σ → CInv c (drun c σ os) from (this _ ⟨⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp [dinit] at h⟩, by simp [dinit, countCleanup, countFn]⟩).cnt
  induction os with
  | nil => exact fun σ h => h
  | cons o os ih => exact fun σ h => ih _ (cinv_step c σ h o)

/-- lib.store.derived.manual: when `fn` never calls `set`, the value of the derived store stays
    initialValue. -/
theorem manual_initial (c : DCfg V) (hc : ∀ x, c.setNow x = none) (a0 init : V) (os : List (DOp V)) :
    (drun c (dinit a0 init) os).d = init := by
  suffices ∀ σ : DS V, σ.d = init → (drun c σ os).d = init from this _ rfl
  induction os with
  | nil => exact fun σ h => h
  | cons o os ih =>
    intro σ h; apply ih
    cases o <;> simp only [dstep, dsub, dunsub, dset, sync, hc] <;> (repeat' split) <;> simp_all

/-- lib.store.derived.restart: when a stopped derived store is started again and `fn` does not set
    a value synchronously, its first subscriber receives the value the store had when it stopped. -/
theorem restart_keeps (c : DCfg V) (σ : DS V) (hi : DInv c σ) (hn : σ.n = 0) (hs : c.setNow σ.a = none) :
    (dsub c σ).log = σ.log ++ [DEv.fn σ.a, DEv.run σ.d] := by
  have hst : σ.started = false := by
    cases h' : σ.started
    · rfl
    · have := (hi.running h').1; omega
  have hcl := (hi.stopped hst).2
  simp [dsub, hn, sync, hcl, hs]

/-! ### toStore -/

/-- lib.store.tostore.initial: in the client variant of this document, the subscription that
    starts the store calls get (step 3.a and the render effect) and its subscriber receives the
    value of get at that time, whatever happened before. -/
theorem tostore_initial (σ : TS V) (hn : σ.n = 0) :
    (tsub .spec σ).log = σ.log ++ [TEv.get, TEv.get, TEv.run σ.g] := by
  by_cases h : σ.value = σ.g <;> simp [tsub, hn, h]

/-- lib.store.tostore.update: while the store has subscribers, a write of the source read by get
    followed by a flush runs get once and notifies every subscriber once with the new value, if
    the value differs from the value of the store (SafeNotEqual, here `≠`). -/
theorem tostore_update (σ : TS V) (ha : σ.alive = true) (v : V) (hv : σ.value ≠ v) :
    (tflush (twrite σ v)).log = σ.log ++ [TEv.get] ++ List.replicate σ.n (TEv.run v) := by
  simp [tflush, twrite, ha, tset, hv]

/-- lib.store.tostore.update (second half): after the last subscriber unsubscribed, a write and a
    flush do not run get. -/
theorem tostore_stopped (σ : TS V) (hn : σ.n = 1) (v : V) :
    (tflush (twrite (tunsub σ) v)).log = σ.log := by
  simp [tflush, twrite, tunsub, hn]

/-- The divergence of the reference implementation (the note of sec-store-tostore, Annex F): with
    get reading a source with value 0, subscribe, write 1, flush, unsubscribe, write 0 and subscribe
    again: the new first subscriber receives the stale value 1 in the reference and 0 here. -/
theorem tostore_ref_restart :
    (trun .ref (tinit (0 : Nat)) [.sub, .write 1, .flush, .unsub, .write 0, .sub]).log.getLast? = some (TEv.run 1) ∧
      (trun .spec (tinit (0 : Nat)) [.sub, .write 1, .flush, .unsub, .write 0, .sub]).log.getLast? = some (TEv.run 0) := by
  decide

/-! ### toStore, server variant -/

/-- lib.store.tostore.server: in the server variant, after any subscriptions, calls of `set` and
    `update` and changes of what get returns, every subscriber has received the value get returned
    when `toStore` was called, and the set argument has been called once for each call of `set`
    (with its argument) and of `update` (with fn applied to the value of get at that time). -/
theorem tostore_server (g0 : V) (os : List (SOp V)) :
    (∀ e ∈ (srun (sinit g0) os).log, ∀ v, e = .run v → v = g0) ∧
      ((srun (sinit g0) os).log.filter (fun e => match e with | .setArg _ => true | .run _ => false)).length =
        (os.filter (fun o => match o with | .set _ | .update _ => true | _ => false)).length := by
  suffices ∀ σ : SS V, σ.value = g0 →
      (srun σ os).value = g0 ∧ (∃ A, (srun σ os).log = σ.log ++ A ∧ (∀ e ∈ A, ∀ v, e = .run v → v = g0) ∧
        (A.filter (fun e => match e with | .setArg _ => true | .run _ => false)).length =
          (os.filter (fun o => match o with | .set _ | .update _ => true | _ => false)).length) by
    obtain ⟨_, A, h1, h2, h3⟩ := this (sinit g0) rfl
    rw [h1]
    simpa [sinit] using And.intro h2 h3
  induction os with
  | nil => intro σ h; exact ⟨h, [], by simp [srun], by simp, by simp⟩
  | cons o os ih =>
    intro σ hσ
    have hv : (sstep σ o).value = g0 := by cases o <;> simpa [sstep] using hσ
    obtain ⟨h0, A, h1, h2, h3⟩ := ih (sstep σ o) hv
    refine ⟨h0, ?_⟩
    cases o with
    | sub =>
      refine ⟨[.run σ.value] ++ A, by simp only [srun]; rw [h1]; simp [sstep], ?_, by simp [h3]⟩
      intro e he v hev
      simp only [List.singleton_append, List.mem_cons] at he
      rcases he with rfl | he
      · cases hev; exact hσ
      · exact h2 e he v hev
    | set x =>
      refine ⟨[.setArg x] ++ A, by simp only [srun]; rw [h1]; simp [sstep], ?_, by simp [h3]⟩
      intro e he v hev
      simp only [List.singleton_append, List.mem_cons] at he
      rcases he with rfl | he
      · cases hev
      · exact h2 e he v hev
    | update f =>
      refine ⟨[.setArg (f σ.g)] ++ A, by simp only [srun]; rw [h1]; simp [sstep], ?_, by simp [h3]⟩
      intro e he v hev
      simp only [List.singleton_append, List.mem_cons] at he
      rcases he with rfl | he
      · cases hev
      · exact h2 e he v hev
    | write w => exact ⟨A, by simp only [srun]; rw [h1]; simp [sstep], h2, by simp [h3]⟩

end FullStore
end SvelteStdlib
