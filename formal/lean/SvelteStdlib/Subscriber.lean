/-
  Annex D (SvelteStdlib): `createSubscriber` (sec-createsubscriber-function), as a counting model
  of one subscriber state.
-/

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Subscriber

/-- The observable calls: of `start` and of the function that `start` returned. -/
inductive SEv where
  | start
  | stop
  deriving DecidableEq, Repr

/-- The state record of createSubscriber (step 1): [[Count]] (`count`), the version of
    [[VersionSource]] (`ver`, sec-incrementsource), and, outside the record, the render effects of
    step 2.c that are alive (`act`) and the queued teardown tasks of step 2.c.iii.1 that have not
    run yet (`pend`). `log` records the calls of start and stop. -/
structure CS where
  count : Nat
  act : Nat
  pend : Nat
  ver : Nat
  log : List SEv
  deriving Repr

/-- The initial state (step 1). -/
def CS.init : CS := ⟨0, 0, 0, 0, []⟩

/-- The operations: a call of *subscribe* in a tracking context or not (step 2; the render effect
    of step 2.c runs, step 2.c.i–ii), the destruction of one of the render effects (its teardown
    queues the task of step 2.c.iii.1), the run of the queued tasks (sec-flush), and a call of
    *update* (step 2.c.i.1). -/
inductive SOp where
  | sub (tracking : Bool)
  | teardown
  | flush
  | update

/-- One operation. -/
def step (σ : CS) : SOp → CS
  | .sub false => σ
  | .sub true =>
    { σ with count := σ.count + 1, act := σ.act + 1,
             log := if σ.count = 0 then σ.log ++ [.start] else σ.log }
  | .teardown => if σ.act = 0 then σ else { σ with act := σ.act - 1, pend := σ.pend + 1 }
  | .flush =>
    let c := σ.count - σ.pend
    if 0 < σ.pend ∧ c = 0 then { σ with count := 0, pend := 0, log := σ.log ++ [.stop], ver := σ.ver + 1 }
    else { σ with count := c, pend := 0 }
  | .update => { σ with ver := σ.ver + 1 }

/-- A sequence of operations. -/
def run (σ : CS) : List SOp → CS
  | [] => σ
  | o :: os => run (step σ o) os

/-- `n` complete subscriptions: start, stop, start, stop, ... -/
def alt : Nat → List SEv
  | 0 => []
  | n + 1 => alt n ++ [.start, .stop]

/-- The invariant: [[Count]] is the number of render effects alive plus the queued teardown tasks,
    and the calls of start and stop alternate, beginning with start, with a final start exactly
    while [[Count]] is positive. -/
def Inv (σ : CS) : Prop :=
  σ.count = σ.act + σ.pend ∧ ∃ n, σ.log = alt n ++ (if 0 < σ.count then [.start] else [])

theorem inv_init : Inv CS.init := ⟨rfl, 0, rfl⟩

theorem inv_step (σ : CS) (o : SOp) (h : Inv σ) : Inv (step σ o) := by
  obtain ⟨hc, n, hl⟩ := h
  cases o with
  | sub t =>
    cases t
    · exact ⟨hc, n, hl⟩
    · refine ⟨by simp [step]; omega, n, ?_⟩
      by_cases h0 : σ.count = 0
      · simp [step, h0, hl]
      · have : 0 < σ.count := Nat.pos_of_ne_zero h0
        simp [step, h0, hl, this]
  | teardown =>
    by_cases h0 : σ.act = 0
    · simp only [step, h0, ite_true]; exact ⟨hc, n, hl⟩
    · simp only [step, h0, ite_false]; exact ⟨by simp; omega, n, by simp [hl]⟩
  | flush =>
    by_cases h1 : 0 < σ.pend ∧ σ.count - σ.pend = 0
    · simp only [step, h1, and_self, ite_true]
      refine ⟨by simp; omega, n + 1, ?_⟩
      have : 0 < σ.count := by omega
      simp [hl, this, alt]
    · simp only [step, h1, ite_false]
      refine ⟨by simp; omega, n, ?_⟩
      have : (0 < σ.count - σ.pend) = (0 < σ.count) := by
        apply propext; constructor <;> intro <;> omega
      simp [hl, this]
  | update => exact ⟨hc, n, hl⟩

theorem inv_run (σ : CS) (ops : List SOp) (h : Inv σ) : Inv (run σ ops) := by
  induction ops generalizing σ with
  | nil => exact h
  | cons o os ih => exact ih _ (inv_step σ o h)

/-- lib.reactivity.subscriber.start, lib.reactivity.subscriber.stop: in every execution, start
    and stop are called alternately, beginning with start; stop is called once for each start
    except the last one while a subscription is active. -/
theorem start_stop_alternate (ops : List SOp) :
    ∃ n, (run CS.init ops).log = alt n ++ (if 0 < (run CS.init ops).count then [.start] else []) :=
  (inv_run CS.init ops inv_init).2

/-- lib.reactivity.subscriber.untracked: *subscribe* outside a tracking context does nothing.
    This holds by the definition of `step` (`rfl`): it checks the transcription of step 2.a, not a
    consequence of it. -/
theorem sub_untracked (σ : CS) : step σ (.sub false) = σ := rfl

/-- lib.reactivity.subscriber.start, lib.reactivity.subscriber.shared: *subscribe* in a reaction
    calls start exactly when no subscription is active ([[Count]] is 0). -/
theorem sub_start (σ : CS) :
    (step σ (.sub true)).log = σ.log ++ (if σ.count = 0 then [.start] else []) := by
  by_cases h : σ.count = 0 <;> simp [step, h]

/-- lib.reactivity.subscriber.rerun: a reaction that re-runs (its render effect is destroyed)
    and calls *subscribe* again keeps the subscription: neither stop nor start is called, and
    [[Count]] is unchanged. -/
theorem rerun_keeps (σ : CS) (h : Inv σ) (ha : 0 < σ.act) :
    (run σ [.teardown, .sub true, .flush]).log = σ.log ∧
    (run σ [.teardown, .sub true, .flush]).count = σ.act := by
  obtain ⟨hc, _⟩ := h
  have h0 : σ.act ≠ 0 := by omega
  have h1 : σ.count ≠ 0 := by omega
  have h2 : ¬ (0 < σ.pend + 1 ∧ σ.count + 1 - (σ.pend + 1) = 0) := by omega
  simp only [run, step, h0, h1, h2, ite_false]
  exact ⟨trivial, by omega⟩

/-- lib.reactivity.subscriber.stop: when the last render effect has been destroyed, the queued
    tasks call stop (once). -/
theorem stop_last (σ : CS) (h : Inv σ) (ha : σ.act = 0) (hp : 0 < σ.pend) :
    (step σ .flush).log = σ.log ++ [.stop] ∧ (step σ .flush).count = 0 := by
  obtain ⟨hc, _⟩ := h
  have : 0 < σ.pend ∧ σ.count - σ.pend = 0 := ⟨hp, by omega⟩
  simp [step, this]

/-- lib.reactivity.subscriber.stop: while a render effect is alive, the queued tasks do not call
    stop. -/
theorem no_stop_while_alive (σ : CS) (h : Inv σ) (ha : 0 < σ.act) : (step σ .flush).log = σ.log := by
  obtain ⟨hc, _⟩ := h
  have : ¬ (0 < σ.pend ∧ σ.count - σ.pend = 0) := by omega
  simp [step, this]

/-- lib.reactivity.subscriber.update: *update* changes the version of [[VersionSource]], so every
    reaction that recorded it (step 2.b) is notified. This unfolds the definition of `step` (step
    2.c.i.1, IncrementSource); that a notified reaction re-runs is the subject of Annex D.1
    (sec-annex-d-lean-theorems). -/
theorem update_notifies (σ : CS) : (step σ .update).ver ≠ σ.ver := by simp [step]

/-- lib.reactivity.subscriber.resubscribe-derived: stopping changes the version of
    [[VersionSource]] (step 2.c.iii.1.b.iii), so a derived that read it while subscribed is
    re-evaluated when it is read again. This unfolds the definition of `step` under `Inv`; the
    re-evaluation is the subject of Annex D.1 (sec-annex-d-lean-theorems). -/
theorem stop_bumps (σ : CS) (h : Inv σ) (ha : σ.act = 0) (hp : 0 < σ.pend) : (step σ .flush).ver = σ.ver + 1 := by
  obtain ⟨hc, _⟩ := h
  have : 0 < σ.pend ∧ σ.count - σ.pend = 0 := ⟨hp, by omega⟩
  simp [step, this]

/-- The number of calls of start minus the number of calls of stop in a log: the number of
    subscriptions to the external source that are held. -/
def held (l : List SEv) : Int := (l.count .start : Int) - (l.count .stop : Int)

theorem held_append (l l' : List SEv) : held (l ++ l') = held l + held l' := by
  simp only [held, List.count_append]; omega

theorem held_alt (n : Nat) : held (alt n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alt, held_append, ih]; simp [held]

/-- lib.reactivity.subscriber.start, lib.reactivity.subscriber.stop: in every execution, the
    number of calls of start minus the number of calls of stop is 1 while [[Count]] is positive
    and 0 otherwise; the second conjunct is the invariant `count = act + pend` (`Inv`): [[Count]]
    is positive exactly while a render effect of step 2.c is alive or its teardown task has not
    run yet. Only the calls of start and stop are counted. `MediaQuery` and `fromStore` are not
    modelled: that this is the number of `change` listeners (lib.reactivity.mediaquery.listener)
    or store subscriptions (the second half of lib.store.fromstore.reactive) held follows only if
    their start adds exactly one and their stop removes it (sec-mediaquery-constructor,
    sec-store-fromstore), which is read off the algorithms, not proved. -/
theorem held_iff_active (ops : List SOp) :
    held (run CS.init ops).log = (if 0 < (run CS.init ops).count then 1 else 0) ∧
    (0 < (run CS.init ops).count ↔ 0 < (run CS.init ops).act + (run CS.init ops).pend) := by
  obtain ⟨hc, n, hl⟩ := inv_run CS.init ops inv_init
  refine ⟨?_, by rw [hc]⟩
  rw [hl, held_append, held_alt]
  split <;> simp [held]

end Subscriber
end SvelteStdlib
