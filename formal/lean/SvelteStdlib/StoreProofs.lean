/-
  Annex D (SvelteStdlib): proofs about the store machine (sec-svelte-store): a store is started
  exactly while it has subscribers (sec-storesubscribe), and the store notification queue
  delivers every notification exactly once, in the order in which it was enqueued
  (sec-store-notification-queue).
-/
import SvelteStdlib.Store

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Store

variable {V : Type} [Inhabited V]

/-- The stores with an id up to `n` are started exactly while they have subscribers. -/
def LiveTo (n : Nat) (σ : St V) : Prop := ∀ x, x ≤ n → ((σ.store x).started = true ↔ (σ.store x).subs ≠ [])

/-- Every store is started ([[Stop]] is not null) exactly while it has subscribers
    (sec-store-records, sec-storesubscribe). -/
def Live (σ : St V) : Prop := ∀ x, (σ.store x).started = true ↔ (σ.store x).subs ≠ []

/-- What an operation keeps of the queue. -/
structure QSame (σ σ' : St V) : Prop where
  queue : σ'.queue = σ.queue
  enq : σ'.enq = σ.enq
  dIdx : σ'.dIdx = σ.dIdx
  dlv : σ'.dlv = σ.dlv
  users : σ'.users = σ.users

theorem QSame.refl (σ : St V) : QSame σ σ := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem QSame.trans {a b d : St V} (h1 : QSame a b) (h2 : QSame b d) : QSame a d :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5⟩

/-- The queue only grows at its end, together with the record of the enqueued notifications. -/
def QExt (σ σ' : St V) : Prop :=
  ∃ L, σ'.queue = σ.queue ++ L ∧ σ'.enq = σ.enq ++ L ∧ σ'.dIdx = σ.dIdx ∧ σ'.dlv = σ.dlv

theorem QExt.refl (σ : St V) : QExt σ σ := ⟨[], by simp, by simp, rfl, rfl⟩

theorem QExt.trans {σ1 σ2 σ3 : St V} (a : QExt σ1 σ2) (b : QExt σ2 σ3) : QExt σ1 σ3 := by
  obtain ⟨L1, a1, a2, a3, a4⟩ := a
  obtain ⟨L2, b1, b2, b3, b4⟩ := b
  exact ⟨L1 ++ L2, by rw [b1, a1]; simp, by rw [b2, a2]; simp, b3.trans a3, b4.trans a4⟩

theorem QSame.ext {σ σ' : St V} (h : QSame σ σ') : QExt σ σ' := ⟨[], by simp [h.1], by simp [h.2], h.3, h.4⟩

theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hf l (f a b) (hf a b h)

/-! ### The primitive operations -/

theorem notify_props (σ : St V) (sid : Nat) (v : V) :
    (notify σ sid v).store = σ.store ∧ (notify σ sid v).sub = σ.sub ∧ (notify σ sid v).users = σ.users ∧
    (notify σ sid v).queue = σ.queue ++ [(sid, v)] ∧ (notify σ sid v).enq = σ.enq ++ [(sid, v)] ∧
    (notify σ sid v).dIdx = σ.dIdx ∧ (notify σ sid v).dlv = σ.dlv := by
  unfold notify; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem foldl_notify (l : List Nat) (σ : St V) (v : V) :
    let τ := l.foldl (fun σ sid => notify σ sid v) σ
    τ.store = σ.store ∧ τ.sub = σ.sub ∧ τ.users = σ.users ∧ QExt σ τ := by
  induction l generalizing σ with
  | nil => exact ⟨rfl, rfl, rfl, QExt.refl σ⟩
  | cons a l ih =>
    simp only [List.foldl]
    have ⟨a1, a2, a3, a4⟩ := ih (notify σ a v)
    have ⟨b1, b2, b3, b4, b5, b6, b7⟩ := notify_props σ a v
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, QExt.trans ⟨[(a, v)], b4, b5, b6, b7⟩ a4⟩

/-- StoreSet changes only the value of the store it writes and appends to the queue; it appends
    nothing to the queue of a store that is not started, and asks for a delivery only if the
    queue was empty. -/
theorem storeSet_props (c : Cfg V) (σ : St V) (st : Nat) (v : V) :
    let r := storeSet c σ st v
    QExt σ r.1 ∧ r.1.sub = σ.sub ∧ r.1.users = σ.users ∧
    (∀ x, (r.1.store x).subs = (σ.store x).subs ∧ (r.1.store x).started = (σ.store x).started) ∧
    ((σ.store st).started = false → QSame σ r.1) ∧
    (r.1.queue ≠ σ.queue → r.2 = σ.queue.isEmpty) ∧
    (∀ x, x ≠ st → r.1.store x = σ.store x) := by
  simp only [storeSet]
  split
  · split
    · rename_i _ hs
      have ⟨a1, a2, a3, a4⟩ := foldl_notify (σ.store st).subs
        { σ with store := upd σ.store st { σ.store st with value := v } } v
      refine ⟨a4, a2, a3, ?_, fun h => absurd (hs.symm.trans h) (by decide), fun _ => rfl, ?_⟩
      · intro x; rw [a1]; by_cases hx : x = st
        · subst hx; simp
        · simp [hx]
      · intro x hx; rw [a1]; simp [hx]
    · rename_i _ hs
      refine ⟨⟨[], by simp, by simp, rfl, rfl⟩, rfl, rfl, ?_,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h, fun x hx => by simp [hx]⟩
      intro x; by_cases hx : x = st
      · subst hx; simp
      · simp [hx]
  · exact ⟨QExt.refl σ, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => QSame.refl σ, fun h => absurd rfl h, fun _ _ => rfl⟩

/-! ### Subscribe -/

/-- The invariant of the loop of DerivedStart over the dependencies of store `st`. -/
structure LoopInv (st : Nat) (σ0 τ : St V) : Prop where
  live : ∀ x, x < st → ((τ.store x).started = true ↔ (τ.store x).subs ≠ [])
  above : ∀ x, st ≤ x → τ.store x = σ0.store x
  q : QSame σ0 τ

/-- A function behaves as `subscribe` for the dependencies of store `st`. -/
def SubOK (sub : St V → Nat → SubKind → St V × Nat) (st : Nat) : Prop :=
  ∀ d τ k, d < st → LiveTo d τ →
    LiveTo d (sub τ d k).1 ∧ (∀ x, d < x → (sub τ d k).1.store x = τ.store x) ∧ QSame τ (sub τ d k).1

theorem derivedLoop_inv (sub : St V → Nat → SubKind → St V × Nat) (st p : Nat) (hs : SubOK sub st)
    (deps : List Nat) (σ0 : St V) (h0 : LoopInv st σ0 σ0) : LoopInv st σ0 (derivedLoop sub st p deps σ0) := by
  unfold derivedLoop
  apply foldl_inv (LoopInv st σ0) _ _ _ _ h0
  intro τ x hτ
  unfold depStep
  split
  · rename_i hd
    have ⟨r1, r2, r3⟩ := hs x.1 τ (.dep p x.2) hd (fun y hy => hτ.live y (Nat.lt_of_le_of_lt hy hd))
    refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
    · simp only [depRun]
      by_cases hyd : y ≤ x.1
      · exact r1 y hyd
      · rw [r2 y (by omega)]; exact hτ.live y hy
    · simp only [depRun]; rw [r2 y (by omega)]; exact hτ.above y hy
    · exact QSame.trans hτ.q ⟨r3.1, r3.2, r3.3, r3.4, r3.5⟩
  · exact hτ

theorem startDerived_props (c : Cfg V) (sub : St V → Nat → SubKind → St V × Nat) (st : Nat)
    (hs : SubOK sub st) (σ1 : St V) (deps : List Nat) (fn : List V → V)
    (hlive : ∀ x, x < st → ((σ1.store x).started = true ↔ (σ1.store x).subs ≠ []))
    (hns : (σ1.store st).started = false) (hne : (σ1.store st).subs ≠ []) :
    let τ := startDerived c sub σ1 st deps fn
    LiveTo st τ ∧ (∀ x, st < x → τ.store x = σ1.store x) ∧ QSame σ1 τ ∧
    (τ.store st).subs = (σ1.store st).subs ∧ (τ.store st).started = true := by
  simp only [startDerived]
  have hN : LoopInv st (newPeriod σ1 st) (newPeriod σ1 st) :=
    ⟨fun x hx => hlive x hx, fun _ _ => rfl, QSame.refl _⟩
  have hL := derivedLoop_inv sub st σ1.nPer hs deps _ hN
  generalize derivedLoop sub st σ1.nPer deps (newPeriod σ1 st) = τ at hL
  have hτst : τ.store st = σ1.store st := hL.above st (Nat.le_refl _)
  have hst3 : ((logFn (startPeriod τ σ1.nPer) st (args ((startPeriod τ σ1.nPer).per σ1.nPer) deps)).store st).started = false := by
    simp [logFn, startPeriod, hτst, hns]
  have ⟨_, _, _, s4, s5, _, s7⟩ := storeSet_props c (logFn (startPeriod τ σ1.nPer) st (args ((startPeriod τ σ1.nPer).per σ1.nPer) deps)) st
    (fn (args ((startPeriod τ σ1.nPer).per σ1.nPer) deps))
  have hq := s5 hst3
  generalize storeSet c (logFn (startPeriod τ σ1.nPer) st (args ((startPeriod τ σ1.nPer).per σ1.nPer) deps)) st
    (fn (args ((startPeriod τ σ1.nPer).per σ1.nPer) deps)) = r at s4 hq s7
  have hs4 : ∀ x, (r.1.store x).subs = (τ.store x).subs ∧ (r.1.store x).started = (τ.store x).started := by
    intro x; have := s4 x; simpa [logFn, startPeriod] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x = st
    · subst hxs; simp [finishStart, (hs4 x).1, hτst, hne]
    · simp [finishStart, hxs]; rw [(hs4 x).1, (hs4 x).2]; exact hL.live x (by omega)
  · intro x hx
    have hxs : x ≠ st := Nat.ne_of_gt hx
    simp [finishStart, hxs]; rw [s7 x hxs]; simp [logFn, startPeriod]; rw [hL.above x (Nat.le_of_lt hx)]; rfl
  · have q1 := hL.q
    exact ⟨by simp [finishStart, hq.1, logFn, startPeriod, q1.1, newPeriod], by simp [finishStart, hq.2, logFn, startPeriod, q1.2, newPeriod],
      by simp [finishStart, hq.3, logFn, startPeriod, q1.3, newPeriod], by simp [finishStart, hq.4, logFn, startPeriod, q1.4, newPeriod],
      by simp [finishStart, hq.5, logFn, startPeriod, q1.5, newPeriod]⟩
  · simp [finishStart, (hs4 st).1, hτst]
  · simp [finishStart]

/-- What `subscribe` does to a state whose stores up to `st` are started exactly while they have
    subscribers, with enough fuel: it keeps that property, does not touch the queue, changes no
    store with a greater id, and leaves the store started, with the new subscription as its
    last subscriber. -/
theorem subscribe_props (c : Cfg V) : ∀ (f st : Nat) (σ : St V) (k : SubKind), st < f → LiveTo st σ →
    LiveTo st (subscribe c f σ st k).1 ∧ (∀ x, st < x → (subscribe c f σ st k).1.store x = σ.store x) ∧
    QSame σ (subscribe c f σ st k).1 ∧
    ((subscribe c f σ st k).1.store st).subs = (σ.store st).subs ++ [σ.nSubs] ∧
    ((subscribe c f σ st k).1.store st).started = true ∧ (subscribe c f σ st k).2 = σ.nSubs := by
  intro f
  induction f with
  | zero => intro st _ _ h; cases h
  | succ f ih =>
  intro st σ k hf hl
  simp only [subscribe]
  have hA : ∀ x, x ≠ st → (addSub σ st k).store x = σ.store x := by intro x hx; simp [addSub, hx]
  have hAst : (addSub σ st k).store st = { σ.store st with subs := (σ.store st).subs ++ [σ.nSubs] } := by
    simp [addSub]
  by_cases hfirst : (σ.store st).subs.isEmpty = true
  · have hsubs : (σ.store st).subs = [] := List.isEmpty_iff.mp hfirst
    have hns : (σ.store st).started = false := by
      cases h : (σ.store st).started with
      | false => rfl
      | true => exact absurd hsubs ((hl st (Nat.le_refl _)).mp h)
    simp only [hfirst, ite_true]
    split
    · -- a writable store
      rename_i init vs stop hk
      refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, trivial⟩
      · intro x hx; by_cases hxs : x = st
        · subst hxs; simp [startWritable, hAst]
        · simp [startWritable, hxs]; rw [hA x hxs]; exact hl x hx
      · intro x hx; have hxs : x ≠ st := Nat.ne_of_gt hx; simp [startWritable, hxs]; exact hA x hxs
      · simp [startWritable, hAst]
      · simp [startWritable]
    · -- a derived store
      rename_i deps init fn hk
      have hsub : SubOK (subscribe c f) st := by
        intro d τ k' hd hld
        have ⟨a, b, q, _⟩ := ih d τ k' (by omega) hld
        exact ⟨a, b, q⟩
      have ⟨a, b, q, d, e⟩ := startDerived_props c (subscribe c f) st hsub (addSub σ st k) deps fn
        (fun x hx => by rw [hA x (Nat.ne_of_lt hx)]; exact hl x (Nat.le_of_lt hx))
        (by rw [hAst]; exact hns) (by rw [hAst]; simp)
      refine ⟨a, fun x hx => by rw [b x hx]; exact hA x (Nat.ne_of_gt hx),
        QSame.trans (show QSame σ (addSub σ st k) from ⟨rfl, rfl, rfl, rfl, rfl⟩) q, by rw [d, hAst], e, trivial⟩
  · simp only [hfirst, Bool.false_eq_true, ite_false]
    have hst : (σ.store st).started = true := (hl st (Nat.le_refl _)).mpr (by
      intro h; rw [h] at hfirst; exact hfirst rfl)
    refine ⟨?_, fun x hx => hA x (Nat.ne_of_gt hx), ⟨rfl, rfl, rfl, rfl, rfl⟩, by rw [hAst], by rw [hAst]; exact hst, trivial⟩
    intro x hx; by_cases hxs : x = st
    · subst hxs; rw [hAst]; simp [hst]
    · rw [hA x hxs]; exact hl x hx

/-! ### Unsubscribe -/

/-- What the unsubscriber does: with enough fuel, it keeps the stores up to the store of the
    subscription started exactly while they have subscribers, does not touch the queue, and
    changes no store with a greater id. -/
theorem unsubscribe_props (c : Cfg V) : ∀ (f : Nat) (σ : St V) (sid : Nat), (σ.sub sid).store < f →
    LiveTo (σ.sub sid).store σ →
    LiveTo (σ.sub sid).store (unsubscribe c f σ sid) ∧
    (∀ x, (σ.sub sid).store < x → (unsubscribe c f σ sid).store x = σ.store x) ∧
    QSame σ (unsubscribe c f σ sid) ∧ (unsubscribe c f σ sid).sub = σ.sub := by
  intro f
  induction f with
  | zero => intro _ _ h; cases h
  | succ f ih =>
  intro σ sid hf hl
  generalize hst : (σ.sub sid).store = st at hf hl ⊢
  rw [unsubscribe]
  simp only [hst]
  split
  · rename_i hmem
    have hsst : (σ.store st).started = true := (hl st (Nat.le_refl _)).mpr (List.ne_nil_of_mem hmem)
    split
    · rename_i hcond
      -- the store is stopped
      have hlive1 : LiveTo st { σ with store := upd σ.store st { σ.store st with subs := (σ.store st).subs.erase sid, started := false } } := by
        intro x hx; by_cases hxs : x = st
        · subst hxs; simp only [upd_same]
          exact ⟨(fun h => by cases h), (fun h => absurd hcond.1 h)⟩
        · simp [hxs]; exact hl x hx
      split
      · rename_i _ _ stop hk
        split
        · refine ⟨fun x hx => hlive1 x hx, fun x hx => by simp [Nat.ne_of_gt hx], ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · refine ⟨hlive1, fun x hx => by simp [Nat.ne_of_gt hx], ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · rename_i deps init fn hk
        simp only [stopDerived]
        -- the loop over the subscriptions of the period
        let P : St V → Prop := fun τ => LiveTo st τ ∧
          (∀ x, st < x → τ.store x = σ.store x) ∧ QSame σ τ ∧ τ.sub = σ.sub
        apply foldl_inv P
        · intro τ sid' ⟨p1, p2, p3, p4⟩
          split
          · rename_i hlt
            have ⟨a, b, q, d⟩ := ih τ sid' (by omega) (fun y hy => p1 y (by omega))
            refine ⟨fun y hy => ?_, fun y hy => ?_, QSame.trans p3 q, d.trans p4⟩
            · by_cases hyd : y ≤ (τ.sub sid').store
              · exact a y hyd
              · rw [b y (by omega)]; exact p1 y hy
            · rw [b y (by omega)]; exact p2 y hy
          · exact ⟨p1, p2, p3, p4⟩
        · refine ⟨fun x hx => ?_, fun x hx => ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · exact hlive1 x hx
          · simp [Nat.ne_of_gt hx]
    · rename_i hcond
      -- the store keeps other subscribers
      refine ⟨fun x hx => ?_, fun x hx => by simp [Nat.ne_of_gt hx], ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      by_cases hxs : x = st
      · subst hxs; simp only [upd_same]
        exact ⟨fun _ he => hcond ⟨he, hsst⟩, fun _ => hsst⟩
      · simp [hxs]; exact hl x hx
  · exact ⟨hl, fun _ _ => rfl, QSame.refl σ, rfl⟩

/-! ### The machine -/

theorem Live.liveTo {σ : St V} (h : Live σ) (n : Nat) : LiveTo n σ := fun x _ => h x

theorem Live.of_liveTo {σ σ' : St V} {n : Nat} (h : Live σ) (h1 : LiveTo n σ') (h2 : ∀ x, n < x → σ'.store x = σ.store x) :
    Live σ' := fun x => by
  by_cases hx : x ≤ n
  · exact h1 x hx
  · rw [h2 x (by omega)]; exact h x

theorem Live.congr {σ σ' : St V} (h : σ'.store = σ.store) (hl : Live σ) : Live σ' := fun x => by
  rw [h]; exact hl x

theorem callRun_props (c : Cfg V) (σ : St V) (sid : Nat) (v : V) :
    (callRun c σ sid v).1.store = σ.store ∧ QSame σ (callRun c σ sid v).1 ∧ .deliver ∉ (callRun c σ sid v).2 := by
  unfold callRun; split
  · refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩; simp
  · exact ⟨rfl, QSame.refl σ, by simp⟩
  · refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩; dsimp only; split <;> simp

/-- The invariant of the machine: every store is started exactly while it has subscribers, the
    delivered notifications followed by the undelivered ones are the enqueued ones, and while
    the queue is not empty a delivery loop is on the control stack. -/
structure Inv (σ : St V) (k : List (Ctl V)) : Prop where
  live : Live σ
  fifo : σ.dlv ++ σ.queue.drop σ.dIdx = σ.enq
  idx : σ.dIdx ≤ σ.queue.length
  loop : σ.queue ≠ [] → .deliver ∈ k

theorem inv_next {σ σ' : St V} {o : Ctl V} {k out : List (Ctl V)} (hi : Inv σ (o :: k)) (ho : o ≠ .deliver)
    (hl : Live σ') (hq : QExt σ σ') (hd : σ'.queue ≠ σ.queue → σ.queue = [] → .deliver ∈ out) :
    Inv σ' (out ++ k) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := hq
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [h1, h2, h3, h4, List.drop_append_of_le_length hi.idx, ← List.append_assoc, hi.fifo]
  · have := hi.idx; rw [h1, h3]; simp; omega
  · intro hne
    by_cases he : σ.queue = []
    · exact List.mem_append_left _ (hd (by rw [he]; exact hne) he)
    · have := hi.loop he
      rcases List.mem_cons.mp this with h | h
      · exact absurd h.symm ho
      · exact List.mem_append_right _ h

theorem storeSet_live (c : Cfg V) (σ : St V) (st : Nat) (v : V) (hl : Live σ) : Live (storeSet c σ st v).1 := by
  have ⟨_, _, _, h, _⟩ := storeSet_props c σ st v
  intro x; rw [(h x).1, (h x).2]; exact hl x

theorem execAct_props (c : Cfg V) (σ : St V) (a : Act V) (hl : Live σ) :
    Live (execAct c σ a).1 ∧ QExt σ (execAct c σ a).1 ∧
    ((execAct c σ a).1.queue ≠ σ.queue → σ.queue = [] → .deliver ∈ (execAct c σ a).2) := by
  cases a with
  | set st v =>
    simp only [execAct]
    split
    · have ⟨a1, _, _, _, _, a6, _⟩ := storeSet_props c σ st v
      refine ⟨storeSet_live c σ st v hl, a1, fun hne he => ?_⟩
      have := a6 hne; rw [he] at this; simp [this]
    · exact ⟨hl, QExt.refl σ, fun h => absurd rfl h⟩
  | subscribe st cb =>
    obtain ⟨a1, a2, a3, -, -, -⟩ := subscribe_props c (st + 1) st σ (.user cb σ.users.length) (by omega)
      (hl.liveTo st)
    have hl1 := Live.of_liveTo hl a1 a2
    obtain ⟨b1, b2, -⟩ := callRun_props c
      { (subscribe c (st + 1) σ st (.user cb σ.users.length)).1 with
        users := (subscribe c (st + 1) σ st (.user cb σ.users.length)).1.users ++ [none] }
      (subscribe c (st + 1) σ st (.user cb σ.users.length)).2
      ((subscribe c (st + 1) σ st (.user cb σ.users.length)).1.store st).value
    have q1 := b2.1.trans a3.1
    exact ⟨Live.congr b1 hl1, ⟨[], q1.trans (List.append_nil _).symm, (b2.2.trans a3.2).trans (List.append_nil _).symm,
      b2.3.trans a3.3, b2.4.trans a3.4⟩, fun h => absurd q1 h⟩
  | unsubscribe h =>
    simp only [execAct]
    split
    · rename_i sid _
      have ⟨a1, a2, a3, _⟩ := unsubscribe_props c ((σ.sub sid).store + 1) σ sid (by omega) (hl.liveTo _)
      exact ⟨Live.of_liveTo hl a1 a2, a3.ext, fun h => absurd a3.1 h⟩
    · exact ⟨hl, QExt.refl σ, fun h => absurd rfl h⟩
  | get st =>
    obtain ⟨a1, a2, a3, -, -, -⟩ := subscribe_props c (st + 1) st σ .getter (by omega) (hl.liveTo st)
    have hl1 := Live.of_liveTo hl a1 a2
    obtain ⟨b1, b2, b3, -⟩ := unsubscribe_props c
      (((subscribe c (st + 1) σ st .getter).1.sub (subscribe c (st + 1) σ st .getter).2).store + 1)
      (subscribe c (st + 1) σ st .getter).1 (subscribe c (st + 1) σ st .getter).2 (by omega) (hl1.liveTo _)
    have q1 := b3.1.trans a3.1
    exact ⟨Live.of_liveTo hl1 b1 b2, ⟨[], q1.trans (List.append_nil _).symm, (b3.2.trans a3.2).trans (List.append_nil _).symm,
      b3.3.trans a3.3, b3.4.trans a3.4⟩, fun h => absurd q1 h⟩

theorem sync_props (c : Cfg V) (σ : St V) (p : Nat) :
    Live σ → Live (sync c σ p).1 ∧ QExt σ (sync c σ p).1 ∧
    ((sync c σ p).1.queue ≠ σ.queue → (sync c σ p).2 = σ.queue.isEmpty) := by
  intro hl
  simp only [sync]
  split
  · split
    · rename_i deps _ fn _
      have ⟨a1, _, _, d, _, f, _⟩ := storeSet_props c { σ with log := σ.log ++ [.fn (σ.per p).store (args (σ.per p) deps)] }
        (σ.per p).store (fn (args (σ.per p) deps))
      exact ⟨fun x => by rw [(d x).1, (d x).2]; exact hl x, a1, f⟩
    · exact ⟨hl, QExt.refl σ, fun h => absurd rfl h⟩
  · exact ⟨hl, QExt.refl σ, fun h => absurd rfl h⟩

theorem inv_deliver (c : Cfg V) {σ τ : St V} {k : List (Ctl V)} {sid : Nat} {v : V} (hi : Inv σ (.deliver :: k))
    (hlt : σ.dIdx < σ.queue.length) (hget : σ.queue[σ.dIdx]'hlt = (sid, v))
    (t1 : τ.store = σ.store) (t2 : τ.queue = σ.queue) (t3 : τ.enq = σ.enq) (t4 : τ.dIdx = σ.dIdx + 1)
    (t5 : τ.dlv = σ.dlv ++ [(sid, v)]) :
    Inv (callRun c τ sid v).1 ((callRun c τ sid v).2 ++ .deliver :: k) := by
  obtain ⟨b1, b2, -⟩ := callRun_props c τ sid v
  refine ⟨Live.congr (b1.trans t1) hi.live, ?_, ?_, fun _ => by simp⟩
  · rw [b2.4, b2.1, b2.3, b2.2, t5, t2, t4, t3, ← hi.fifo, List.drop_eq_getElem_cons hlt, hget]; simp
  · have := hi.idx; rw [b2.1, b2.3, t2, t4]; omega

theorem step_inv (c : Cfg V) (σ : St V) (k : List (Ctl V)) (σ' : St V) (k' : List (Ctl V))
    (hi : Inv σ k) (hs : step c σ k = some (σ', k')) : Inv σ' k' := by
  cases k with
  | nil => simp [step] at hs
  | cons o k =>
    cases o with
    | act a =>
      simp only [step] at hs; injection hs with hs; injection hs with h1 h2; subst h1; subst h2
      have ⟨a1, a2, a3⟩ := execAct_props c σ a hi.live
      exact inv_next hi (by simp) a1 a2 a3
    | deliver =>
      simp only [step] at hs
      split at hs
      · rename_i sid v hq
        injection hs with hs; injection hs with h1 h2; subst h1; subst h2
        have hlt : σ.dIdx < σ.queue.length := by
          cases h : σ.queue[σ.dIdx]? with
          | none => rw [h] at hq; cases hq
          | some _ => exact (List.getElem?_eq_some_iff.mp h).1
        have hget : σ.queue[σ.dIdx]'hlt = (sid, v) := by
          have := List.getElem?_eq_getElem hlt; rw [this] at hq; injection hq
        exact inv_deliver c hi hlt hget rfl rfl rfl rfl rfl
      · rename_i hq
        injection hs with hs; injection hs with h1 h2; subst h1; subst h2
        have hge : σ.queue.length ≤ σ.dIdx := by
          cases h : σ.queue[σ.dIdx]? with
          | none => exact List.getElem?_eq_none_iff.mp h
          | some x => rw [h] at hq; cases hq
        refine ⟨hi.live, ?_, by simp, fun h => absurd rfl h⟩
        have := hi.fifo
        rw [List.drop_eq_nil_of_le hge] at this
        simpa using this
    | sync p =>
      simp only [step] at hs; injection hs with hs; injection hs with h1 h2; subst h1; subst h2
      have ⟨a1, a2, a3⟩ := sync_props c σ p hi.live
      exact inv_next hi (by simp) a1 a2 (fun hne he => by rw [a3 hne, he]; simp)
    | bind h sid =>
      simp only [step] at hs; injection hs with hs; injection hs with h1 h2; subst h1; subst h2
      exact ⟨hi.live, hi.fifo, hi.idx, fun h => by
        rcases List.mem_cons.mp (hi.loop h) with e | e
        · cases e
        · exact e⟩

theorem reach_inv (c : Cfg V) {σ : St V} {k : List (Ctl V)} (h : Reach c σ k) : Inv σ k := by
  induction h with
  | init prog => exact ⟨fun x => by simp [init], by simp [init], by simp [init], fun h => (h rfl).elim⟩
  | step _ hs ih => exact step_inv c _ _ _ _ ih hs

/-! ### Main theorems -/

/-- sec-store-records, sec-storesubscribe: in every reachable configuration a store is started
    (its [[Stop]] is not null) exactly while it has at least one subscriber. -/
theorem reach_started_iff_subscribers (c : Cfg V) {σ : St V} {k : List (Ctl V)} (h : Reach c σ k) (st : Nat) :
    (σ.store st).started = true ↔ (σ.store st).subs ≠ [] :=
  (reach_inv c h).live st

/-- sec-store-notification-queue: the delivered notifications followed by the undelivered part
    of the queue are exactly the enqueued notifications, in order. -/
theorem reach_queue_fifo (c : Cfg V) {σ : St V} {k : List (Ctl V)} (h : Reach c σ k) :
    σ.dlv ++ σ.queue.drop σ.dIdx = σ.enq :=
  (reach_inv c h).fifo

/-- sec-store-notification-queue: when the machine has stopped (the control stack is empty), the
    queue is empty and every enqueued notification has been delivered exactly once, in the order
    in which it was enqueued. -/
theorem reach_quiescent_delivered (c : Cfg V) {σ : St V} (h : Reach c σ []) :
    σ.queue = [] ∧ σ.dlv = σ.enq := by
  have hi := reach_inv c h
  have hq : σ.queue = [] := Classical.byContradiction fun hne => by simpa using hi.loop hne
  refine ⟨hq, ?_⟩
  have := hi.fifo; rw [hq] at this; simpa using this

/-- sec-storesubscribe step 4: subscribing to a writable store calls its start function exactly
    when the store had no subscriber. -/
theorem subscribe_writable_start (c : Cfg V) (f : Nat) (σ : St V) (st : Nat) (k : SubKind) {v : V} {vs : List V}
    {stop : Bool} (hk : c.kind st = .writable v vs stop) :
    (subscribe c (f + 1) σ st k).1.log = σ.log ++ (if (σ.store st).subs = [] then [.start st] else []) := by
  simp only [subscribe]
  by_cases he : (σ.store st).subs = []
  · simp [he, hk, startWritable, addSub]
  · have : (σ.store st).subs.isEmpty = false := by cases h : (σ.store st).subs <;> simp_all
    simp [he, this, addSub]

/-- sec-storesubscribe step 6: calling the unsubscriber of a subscription to a writable store
    whose start function returned a stop function calls it exactly when that subscription was
    the last one. -/
theorem unsubscribe_writable_stop (c : Cfg V) (f : Nat) (σ : St V) (sid : Nat) {v : V} {vs : List V}
    (hk : c.kind (σ.sub sid).store = .writable v vs true) (hl : Live σ) (hin : sid ∈ (σ.store (σ.sub sid).store).subs) :
    (unsubscribe c f σ sid).log =
      σ.log ++ (if ((σ.store (σ.sub sid).store).subs.erase sid) = [] then [.stop (σ.sub sid).store] else []) := by
  have hs : (σ.store (σ.sub sid).store).started = true := (hl _).2 (List.ne_nil_of_mem hin)
  unfold unsubscribe
  by_cases he : (σ.store (σ.sub sid).store).subs.erase sid = []
  · simp [hin, he, hs, hk]
  · simp [hin, he]

/-- sec-storesubscribe step 6: an unsubscriber that has already been called does nothing. -/
theorem unsubscribe_twice (c : Cfg V) (f : Nat) (σ : St V) (sid : Nat)
    (hn : sid ∉ (σ.store (σ.sub sid).store).subs) : unsubscribe c f σ sid = σ := by
  unfold unsubscribe; simp [hn]

end Store
end SvelteStdlib
