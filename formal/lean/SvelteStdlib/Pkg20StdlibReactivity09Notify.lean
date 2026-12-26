/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: the requirements about `set` (sec-storeset,
  sec-store-notification-queue) and about unsubscribers (sec-storesubscribe, step 6).
-/
import SvelteStdlib.Pkg20StdlibReactivity09Proofs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Store (upd)

variable {H : Nat → List Val → List Ev → Code} {b n k : Nat} {w w' : World} {r : Res}

/-! ## The queue -/

/-- lib.store.queue.reentrant, lib.store.queue.snapshot: a `set` that is called during a delivery (the queue is not empty) delivers nothing: its notifications, and those of every set that its invalidate callbacks make, are appended to the queue. -/
theorem nested_set {s : Nat} {v : Val} (h : run H k (.set s v) w = some (r, w')) (q : w.queue ≠ []) {l : List Ev} (hl : w'.log = w.log ++ l) (c : Calm l) :
    dels l = [] ∧ w'.queue = w.queue ++ enqs l := by
  obtain ⟨l', h1, h2, _⟩ := run_fifo k _ h
  rw [h1] at hl; cases seg_eq hl
  exact (h2 c).1.1 q

/-- lib.store.queue.reentrant, lib.store.queue.snapshot: before the outermost `set` returns, every notification that was enqueued since it was called, by it or by any set that callbacks made, has been delivered, exactly once, in the order in which the notifications were enqueued, whether or not the
    subscriber has unsubscribed; and the queue is empty. -/
theorem outermost_set {s : Nat} {v : Val} (h : run H k (.set s v) w = some (r, w')) (q : w.queue = []) {l : List Ev} (hl : w'.log = w.log ++ l) (c : Calm l) :
    w'.queue = [] ∧ dels l = enqs l := by
  obtain ⟨l', h1, h2, _⟩ := run_fifo k _ h
  rw [h1] at hl; cases seg_eq hl
  exact (h2 c).1.2 q

/-- Outside a delivery the queue is empty: the same for every call of user code, so that the hypothesis of `outermost_set` holds for each `set` that is not called during a delivery. -/
theorem call_queue {f : Val} {args : List Val} (h : run H k (.call .user f args) w = some (r, w')) {l : List Ev} (hl : w'.log = w.log ++ l) (c : Calm l) :
    (w.queue = [] → w'.queue = [] ∧ dels l = enqs l) ∧ (w.queue ≠ [] → dels l = [] ∧ w'.queue = w.queue ++ enqs l) := by
  obtain ⟨l', h1, h2, _⟩ := run_fifo k _ h
  rw [h1] at hl; cases seg_eq hl
  obtain ⟨⟨m, rfl, h3⟩, _⟩ := h2 c
  exact ⟨h3.2, h3.1⟩

/-! ## One set -/

/-- Only the exception of a callback ends step 6 or step 7 of StoreSet with an exception. -/
theorem loops_err (k : Nat) : (∀ {w w' : World} {e : Exn} {s t : Nat} {last : Option Nat} {l : List Ev}, run H k (.visit s t last) w = some (.err e, w') → w'.log = w.log ++ l → ¬ Calm l) ∧
    (∀ {w w' : World} {e : Exn} {i : Nat} {l : List Ev}, run H k (.drain i) w = some (.err e, w') → w'.log = w.log ++ l → ¬ Calm l) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    refine ⟨fun {w w' e s t last l} h hl => ?_, fun {w w' e i l} h hl => ?_⟩
    · rcases visit_inv h with ⟨_, h, _⟩ | ⟨sid, j, ns, hj, ⟨e', h, _⟩ | ⟨x, w1, h, h2⟩⟩
      · cases h
      · obtain ⟨l', h1, _, h3⟩ := run_fifo j _ h
        rw [h1] at hl; cases seg_eq hl
        exact calm_threw (y := .inv t sid) trivial (h3 _ _ _ _ rfl rfl)
      · obtain ⟨l', h1, _⟩ := run_fifo j _ h
        obtain ⟨m, h3, _⟩ := run_fifo j _ h2
        have := (ih j hj).1 h2 h3
        have e1 : l = l' ++ ([.enq t sid (w1.store s).value] ++ m) := by
          rw [h3] at hl; simp only [World.push] at hl; rw [h1] at hl
          simp only [List.append_assoc] at hl ⊢; exact (seg_eq hl).symm
        rw [e1, calm_append, calm_append]; exact fun c => this c.2.2
    · rcases drain_inv h with ⟨_, h, _⟩ | ⟨t, sid, v, j, q, hj, ⟨e', h, _⟩ | ⟨x, w1, h, h2⟩⟩
      · cases h
      · obtain ⟨l', h1, _, h3⟩ := run_fifo j _ h
        rw [h1] at hl; cases seg_eq hl
        exact calm_threw (y := .deliver t sid) trivial (h3 _ _ _ _ rfl rfl)
      · obtain ⟨l', h1, _⟩ := run_fifo j _ h
        obtain ⟨m, h3, _⟩ := run_fifo j _ h2
        have := (ih j hj).2 h2 h3
        have e1 : l = l' ++ m := by rw [h3, h1, List.append_assoc] at hl; exact (seg_eq hl).symm
        rw [e1, calm_append]; exact fun c => this c.2

/-- Step 6 of StoreSet visits every subscriber that has not left when it ends, and enqueues a notification for every record that it visits. -/
theorem visit_all (k : Nat) : ∀ {b n : Nat} {w w1 : World} {s t : Nat} {last : Option Nat} {x : Val}, Inv w → b ≤ w.log.length → n ≤ w.nsub → Pre b n w (.visit s t last) → run H k (.visit s t last) w = some (.ok x, w1) →
    (∀ sid ∈ (w1.store s).subs, (∀ l, last = some l → l < sid) → ∃ x, Ev.enq t sid x ∈ w1.log) ∧
    ∀ sid f a, Ev.call (.inv t sid) f a ∈ w1.log → Ev.call (.inv t sid) f a ∈ w.log ∨ ∃ x, Ev.enq t sid x ∈ w1.log := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b n w wf s t last x I hb hn hp h
    rcases visit_inv h with ⟨ns, _, rfl⟩ | ⟨sid0, j, ns, hj, ⟨e, _, h⟩ | ⟨y, w1, h, h2⟩⟩
    · refine ⟨fun sid hs hl => ?_, fun _ _ _ h => .inl h⟩
      obtain ⟨y, e, h1⟩ := nextSub_none ns sid hs
      exact absurd (hl y e) (Nat.not_lt.2 h1)
    · cases h
    · obtain ⟨C, P, pre, l, hl, hn'⟩ := visit_next (j := j) (fun m _ => run_steps m) I hb hn hp ns h
      have S2 := C.tail P
      have I2 := S2.inv I
      have hb2 := Nat.le_trans hb S2.grow.len
      have hn2 := Nat.le_trans hn S2.grow.nsub
      have S3 := run_steps j _ I2 hb2 hn2 pre h2
      obtain ⟨i1, i2⟩ := ih j hj I2 hb2 hn2 pre h2
      have e0 : Ev.enq t sid0 (w1.store s).value ∈ wf.log := S3.grow.mem (by simp [World.push])
      refine ⟨fun sid hs hlast => ?_, fun sid f a hm => ?_⟩
      · rcases Nat.lt_trichotomy sid sid0 with lt | rfl | gt
        · exfalso
          have If := S3.inv I2
          have G := S2.grow.trans S3.grow
          obtain ⟨m1, _, m3⟩ := nextSub_some (I.sorted s) ns
          have lt2 : sid < w.nsub := Nat.lt_trans lt (I.mem s _ m1).1
          have e1 := (If.mem s sid hs).2
          rw [G.sub sid lt2] at e1
          have j1 := I.joined sid lt2
          rw [e1] at j1
          have no : sid ∉ (look w.log s).subs := by
            rw [(I.view s).2.1]; intro hm; exact absurd (m3 sid hm hlast) (Nat.not_le.2 lt)
          obtain ⟨c, hc⟩ := G.log
          have := no_return j1 no c (by rw [← hc]; exact If.legal)
          rw [← hc, (If.view s).2.1] at this
          exact this hs
        · exact ⟨_, e0⟩
        · exact i1 sid hs fun l e => by cases e; exact gt
      · rcases i2 sid f a hm with h | h
        · simp only [World.push, List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · rw [hl] at h
            simp only [List.mem_append, List.mem_cons] at h
            rcases h with h | h | h
            · exact .inl h
            · cases h; exact .inr ⟨_, e0⟩
            · exact absurd (hn' _ h) (Nat.not_succ_le_self _)
          · cases h
        · exact .inr h

/-- Step 6 of StoreSet delivers no notification of its own set. -/
theorem visit_dels {s t : Nat} {last : Option Nat} (I : Inv w) (hb : b ≤ w.log.length) (hn : n ≤ w.nsub) (hp : Pre b n w (.visit s t last)) (h : run H k (.visit s t last) w = some (r, w'))
    (h0 : ∀ sid x, Ev.enq t sid x ∉ w.log) {l : List Ev} (hl : w'.log = w.log ++ l) (c : Calm l) : ∀ sid f a, Ev.call (.deliver t sid) f a ∉ l := by
  intro sid f a hm
  have hd : (t, sid, arg a 0) ∈ dels l := mem_dels.2 ⟨f, a, hm, rfl⟩
  obtain ⟨l', h1, h2, _⟩ := run_fifo k _ h
  rw [h1] at hl; cases seg_eq hl
  have qv := (h2 c).1.2
  by_cases q : w.queue = []
  · have st := run_steps k _ I hb hn hp h
    rcases visit_inv h with ⟨_, _, rfl⟩ | ⟨sid0, j, ns, hj, ⟨e, h3, rfl⟩ | ⟨y, w1, h3, h4⟩⟩
    · have : l = [] := by simpa using h1
      subst this; cases hm
    · obtain ⟨m, h5, _, h6⟩ := run_fifo j _ h3
      rw [h1] at h5; cases seg_eq h5
      exact calm_threw (y := .inv t sid0) trivial (h6 _ _ _ _ rfl rfl) c
    · obtain ⟨C, P, pre, m, hm1, hm2⟩ := visit_next (j := j) (fun m _ => run_steps m) I hb hn hp ns h3
      obtain ⟨m2, h5, h6, _⟩ := run_fifo j _ h4
      have e : l = (.call (.inv t sid0) (w.sub sid0).inv [] :: m) ++ (.enq t sid0 (w1.store s).value :: m2) := by
        rw [h5] at h1; simp only [World.push] at h1; rw [hm1] at h1
        have h1 : w.log ++ ((.call (.inv t sid0) (w.sub sid0).inv [] :: m) ++ (.enq t sid0 (w1.store s).value :: m2)) = w.log ++ l := by simpa using h1
        exact (seg_eq h1).symm
      rw [e] at hm
      rcases List.mem_append.1 hm with hm | hm
      · -- a notification of the set `t` was not enqueued yet
        have L1 := (C.inv I).legal
        have hm : Ev.call (.deliver t sid) f a ∈ w1.log := by rw [hm1]; exact List.mem_append_right _ hm
        obtain ⟨p, p2, e2⟩ := List.append_of_mem hm
        obtain ⟨_, _, v, _, h7, _⟩ := L1.at e2
        have h7 : Ev.enq t sid v ∈ w1.log := by rw [e2]; exact List.mem_append_left _ h7
        rw [hm1] at h7
        rcases List.mem_append.1 h7 with h7 | h7
        · exact h0 _ _ h7
        · rcases List.mem_cons.1 h7 with h7 | h7
          · cases h7
          · exact absurd (hm2 _ h7) (Nat.not_succ_le_self _)
      · have hm : Ev.call (.deliver t sid) f a ∈ m2 := by simpa using hm
        have c2 : Calm m2 := fun x hx => c x (by rw [e]; simp [hx])
        have := (h6 c2).1.2 (by simp [World.push])
        have hd : (t, sid, arg a 0) ∈ dels m2 := mem_dels.2 ⟨f, a, hm, rfl⟩
        rw [this] at hd; cases hd
  · rw [qv q] at hd; cases hd

/-- lib.store.writable.set, lib.store.writable.order, lib.store.writable.invalidate, lib.store.writable.invalidate-subscribe, lib.store.queue.snapshot: a `set` of a changed value on a started store, for all callbacks. The set is
    identified by its position `t` in the log. It returns normally, and its events are the write; then `A`, the events of step 6 and of the invalidate callbacks; then `B`, those of the delivery.
    Every subscriber that has not left when `A` ends, whether it was subscribed at the call or joined during `A`, was enqueued in `A`; the set enqueues nobody in `B` (so the changes of the subscribers made by run callbacks do not matter); it
    calls invalidate callbacks only in `A`, and run callbacks only in `B`; whoever it invalidates is also enqueued. If the queue was empty, the notifications of the set are delivered in `B`: those of `A`, in the same order. If the set was called
    during a delivery, they are at the end of the queue, and there is no `B`. -/
theorem set_notifies {s : Nat} {v : Val} (R : Reach w) (h : run H k (.set s v) w = some (r, w')) (ne : safeEq (w.store s).value v = false) (st : (w.store s).stop ≠ none)
    (c : ∀ l, w'.log = w.log ++ l → Calm l) :
    r = .ok .undef ∧ ∃ A B, w'.log = w.log ++ .wrote s v :: (A ++ B) ∧
      (∃ j x w1, run H j (.visit s w.log.length none) (w.write s v) = some (.ok x, w1) ∧ w1.log = w.log ++ .wrote s v :: A) ∧
      (∀ sid ∈ (look (w.log ++ .wrote s v :: A) s).subs, ∃ x, Ev.enq w.log.length sid x ∈ A) ∧
      (∀ sid x, Ev.enq w.log.length sid x ∉ B) ∧
      (∀ sid f a, Ev.call (.inv w.log.length sid) f a ∉ B) ∧
      (∀ sid f a, Ev.call (.deliver w.log.length sid) f a ∉ A) ∧
      (∀ sid f a, Ev.call (.inv w.log.length sid) f a ∈ A → ∃ x, Ev.enq w.log.length sid x ∈ A) ∧
      Joined A ∧
      (w.queue = [] → ofSet w.log.length (dels B) = ofSet w.log.length (enqs A)) ∧
      (w.queue ≠ [] → B = [] ∧ dels A = [] ∧ w'.queue = w.queue ++ enqs A) := by
  have hs : s < w.nstore := by
    rcases Nat.lt_or_ge s w.nstore with h | h
    · exact h
    · exact absurd (R.inv.unborn s h).2 st
  have s1 : Step 0 0 w (w.write s v) := .write s v hs ne
  have I1 := s1.inv R.inv
  have hlen : (w.write s v).log.length = w.log.length + 1 := by simp [World.write]
  have wl : (w.write s v).log = w.log ++ [.wrote s v] := rfl
  have pre : Pre w.log.length w.nsub (w.write s v) (.visit s w.log.length none) := visit_pre R.inv (Nat.le_refl _) st
  have noEnq : ∀ sid x, Ev.enq w.log.length sid x ∉ (w.write s v).log := by
    intro sid x hm
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    obtain ⟨_, _, _, _, h4, _⟩ := I1.legal.at e
    obtain ⟨_, h5, _⟩ := pre.2.2.2 sid _ _ (by rw [e]; exact List.mem_append_left _ h4)
    cases h5
  rcases set_inv h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, j, hj, h⟩⟩
  · rw [ne] at h1; cases h1
  · exact absurd h1 st
  · rcases h with ⟨e, h, _⟩ | ⟨x, w1, h, h2⟩
    · obtain ⟨l, h1, _⟩ := run_fifo j _ h
      refine absurd ?_ ((loops_err j).1 h h1)
      have := c (.wrote s v :: l) (by rw [h1, wl]; simp)
      exact fun e he => this e (List.mem_cons_of_mem _ he)
    · have V := run_steps j _ I1 (by omega) (Nat.le_refl _) pre h
      have I2 := V.inv I1
      obtain ⟨A, a1, a2, _⟩ := run_fifo j _ h
      have a1' : w1.log = w.log ++ .wrote s v :: A := by rw [a1, wl]; simp
      obtain ⟨v1, v2⟩ := visit_all j I1 (by omega) (Nat.le_refl _) pre h
      have inA : ∀ sid x, Ev.enq w.log.length sid x ∈ w1.log → Ev.enq w.log.length sid x ∈ A := by
        intro sid x hm; rw [a1] at hm
        exact (List.mem_append.1 hm).resolve_left (noEnq sid x)
      have p1 : ∀ sid ∈ (look (w.log ++ .wrote s v :: A) s).subs, ∃ x, Ev.enq w.log.length sid x ∈ A := by
        intro sid hm; rw [← a1', (I2.view s).2.1] at hm
        obtain ⟨x, hx⟩ := v1 sid hm (by simp); exact ⟨x, inA _ _ hx⟩
      have p2 : ∀ sid f a, Ev.call (.inv w.log.length sid) f a ∈ A → ∃ x, Ev.enq w.log.length sid x ∈ A := by
        intro sid f a hm
        rcases v2 sid f a (by rw [a1]; exact List.mem_append_right _ hm) with h | ⟨x, h⟩
        · obtain ⟨_, h5, _⟩ := pre.2.2.2 sid _ _ h; cases h5
        · exact ⟨x, inA _ _ h⟩
      rcases h2 with ⟨q, h2⟩ | ⟨q, rfl, rfl⟩
      · obtain ⟨B, b1, b2, _⟩ := run_fifo j _ h2
        have c' := c (.wrote s v :: (A ++ B)) (by rw [b1, a1']; simp)
        have c' := calm_append.1 (show Calm (A ++ B) from fun e he => c' e (List.mem_cons_of_mem _ he))
        have d1 := visit_dels I1 (by omega) (Nat.le_refl _) pre h noEnq a1 c'.1
        obtain ⟨B', b3, b4⟩ := (run_steps (b := w1.log.length) (n := 0) j (.drain 0) I2 (Nat.le_refl _) (Nat.zero_le _) trivial h2).seg
        rw [b1] at b3; cases seg_eq b3
        have lt : w.log.length < w1.log.length := by rw [a1']; simp
        have n1 : ∀ sid x, Ev.enq w.log.length sid x ∉ B := fun sid x hm => absurd (b4 _ hm) (Nat.not_le.2 lt)
        have n2 : ∀ sid f a, Ev.call (.inv w.log.length sid) f a ∉ B := fun sid f a hm => absurd (b4 _ hm) (Nat.not_le.2 lt)
        have ro : r = .ok .undef := by
          rcases drain_ok : r with x' | e
          · subst drain_ok
            have O : ∀ (k : Nat) {i : Nat} {w w' : World} {x : Val}, run H k (.drain i) w = some (.ok x, w') → x = .undef := by
              intro k
              induction k using Nat.strongRecOn with
              | ind k ih =>
                intro i w w' x h
                rcases drain_inv h with ⟨_, h, _⟩ | ⟨_, _, _, j, _, hj, ⟨_, _, h⟩ | ⟨_, _, _, h⟩⟩
                · cases h; rfl
                · cases h
                · exact ih j hj h
            rw [O j h2]
          · subst drain_ok; exact absurd c'.2 ((loops_err j).2 h2 b1)
        obtain ⟨⟨f1, _⟩, j1⟩ := a2 c'.1
        obtain ⟨f2, f3⟩ := (b2 c'.2).1 (Nat.zero_le _)
        have q' : (w.write s v).queue = [] := q
        rw [q'] at f1; simp only [List.nil_append] at f1
        refine ⟨ro, A, B, by rw [b1, a1']; simp, ⟨j, x, w1, h, a1'⟩, p1, n1, n2, d1, p2, j1, fun _ => ?_, fun h => absurd q h⟩
        have z1 : ofSet w.log.length (enqs B) = [] := ofSet_nil fun sid v hm => n1 _ _ (mem_enqs.1 hm)
        have z2 : ofSet w.log.length (dels A) = [] := ofSet_nil fun sid v hm => by
          obtain ⟨f, a, hm, _⟩ := mem_dels.1 hm; exact d1 _ _ _ hm
        rw [f3, List.drop_zero, ofSet_append, z1, List.append_nil, f1, ofSet_append, z2, List.nil_append]
      · have c' := c (.wrote s v :: A) a1'
        have c' : Calm A := fun e he => c' e (List.mem_cons_of_mem _ he)
        have d1 := visit_dels I1 (by omega) (Nat.le_refl _) pre h noEnq a1 c'
        obtain ⟨⟨f1, f2⟩, j1⟩ := a2 c'
        have f2 := f2 q
        rw [f2] at f1
        refine ⟨rfl, A, [], by rw [a1']; simp, ⟨j, x, _, h, a1'⟩, p1, by simp, by simp, d1, p2, j1, fun h => absurd h q, fun _ => ⟨rfl, f2, f1.symm⟩⟩

/-- lib.store.writable.set, lib.store.writable.order: if no invalidate callback of the set writes the store or changes its subscribers (in `A`), the notifications of the set are exactly one for each subscriber that the store had at the call, in the order in which they
    subscribed, with the value `v` (a function that is subscribed several times is the run callback of several subscribers). -/
theorem quiet_notifies {s : Nat} {v : Val} {l A : List Ev} (L : Legal (l ++ .wrote s v :: A)) (hA : ∀ sid ∈ (look (l ++ .wrote s v :: A) s).subs, ∃ x, Ev.enq l.length sid x ∈ A)
    (q1 : ∀ x, Ev.wrote s x ∉ A) (q2 : ∀ sid f i, Ev.join s sid f i ∉ A) (q3 : ∀ sid, Ev.leave s sid ∉ A) (hm : ∃ v x y z, Ev.made s v x y z ∈ l) (hs : (look l s).subs.Pairwise (· < ·)) :
    ofSet l.length (enqs A) = (look l s).subs.map (fun sid => (sid, v)) := by
  obtain ⟨v0, x0, y0, z0, hm⟩ := hm
  have q4 : ∀ v x y z, Ev.made s v x y z ∉ A := by
    have := made_once L (a := l ++ [.wrote s v]) (c := A) (by simp) (List.mem_append_left _ hm); exact this
  have S : ∀ A1 A2, A = A1 ++ A2 → (look (l ++ .wrote s v :: A1) s).subs = (look l s).subs ∧ (look (l ++ .wrote s v :: A1) s).val = v := by
    intro A1 A2 e
    have e1 := look_snoc l (.wrote s v) s
    rw [look_cons, look_subs (fun sid f i h => q2 sid f i (by rw [e]; exact List.mem_append_left _ h)) (fun sid h => q3 sid (by rw [e]; exact List.mem_append_left _ h)),
      look_val (fun x h => q1 x (by rw [e]; exact List.mem_append_left _ h)) (fun v x y z h => q4 v x y z (by rw [e]; exact List.mem_append_left _ h)), e1]
    simp [View.next]
  -- what a notification of the set says
  have N : ∀ sid x, Ev.enq l.length sid x ∈ A → sid ∈ (look l s).subs ∧ x = v := by
    intro sid x hm
    obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hm
    obtain ⟨s1, r, i, h1, h2, h3, _⟩ := L.at (a := l ++ .wrote s v :: A1) (e := .enq l.length sid x) (c := A2) (by simp)
    have gt : l[l.length]? = none := by simp
    obtain ⟨p, p2, e⟩ := List.append_of_mem h2
    have LL : Legal (l ++ .wrote s v :: A1) := by
      have L : Legal ((l ++ .wrote s v :: A1) ++ (.enq l.length sid x :: A2)) := by simpa using L
      exact L.left
    obtain ⟨_, s2, r2, v2, h4, h5, h6, _⟩ := LL.at e
    -- the set `l.length` wrote `s`
    have lt := (List.getElem?_eq_some_iff.1 h6).1
    have h6' : (l ++ .wrote s v :: A1)[l.length]? = some (.wrote s2 v2) := by rw [e, List.getElem?_append_left lt]; exact h6
    simp at h6'; obtain ⟨rfl, rfl⟩ := h6'
    obtain ⟨rfl, _, _⟩ := join_unique LL h1 (by rw [e]; exact List.mem_append_left _ h4)
    refine ⟨?_, by rw [h3]; exact (S A1 (.enq l.length sid x :: A2) rfl).2⟩
    -- the prefix `p` ends after the write
    rcases split_two e with ⟨_, e1, _⟩ | ⟨m, rfl⟩ | ⟨m, e1⟩
    · cases e1
    · have : A1 = m ++ .call (.inv l.length sid) i [] :: p2 := by
        have e : l ++ .wrote s1 v :: A1 = l ++ .wrote s1 v :: (m ++ .call (.inv l.length sid) i [] :: p2) := by simpa using e
        have := seg_eq e; simpa using this
      rw [(S m (.call (.inv l.length sid) i [] :: p2 ++ .enq l.length sid x :: A2) (by rw [this]; simp)).1] at h5; exact h5
    · rw [e1] at lt; simp at lt; omega
  have sorted : ((ofSet l.length (enqs A)).map (·.1)).Pairwise (· < ·) := by
    have := notified_sorted L l.length
    have e : enqs (l ++ .wrote s v :: A) = enqs l ++ enqs A := by rw [enqs_append]; rfl
    rw [e, ofSet_append, List.map_append, List.pairwise_append] at this
    exact this.2.1
  have fsts : (ofSet l.length (enqs A)).map (·.1) = (look l s).subs := by
    refine sorted_eq sorted hs fun sid => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨⟨sid', x⟩, h9, rfl⟩ := List.mem_map.1 h
      exact (N _ _ (mem_enqs.1 (mem_ofSet.1 h9))).1
    · obtain ⟨x, hx⟩ := hA sid (by rw [(S A [] (by simp)).1]; exact h)
      exact List.mem_map.2 ⟨(sid, x), mem_ofSet.2 (mem_enqs.2 hx), rfl⟩
  rw [← fsts, List.map_map]
  have : ∀ p ∈ ofSet l.length (enqs A), p = ((fun sid => (sid, v)) ∘ (·.1)) p := by
    rintro ⟨sid, x⟩ h
    have := (N _ _ (mem_enqs.1 (mem_ofSet.1 h))).2
    simp [this]
  exact (List.map_id _).symm.trans (List.map_congr_left fun p hp => this p hp)

/-- The object 0 is the function that does nothing, in every state of a program. -/
theorem noop_fn (R : Reach w) : w.fnOf noopFn = some .noop := by
  obtain ⟨m, h⟩ := R
  exact h.grow.fnOf (init_inv m) (by simp [World.fnOf, init, noopFn])

/-- Step 6 of StoreSet when no subscriber has an invalidate callback. -/
theorem visit_plain (k : Nat) : ∀ {w w1 : World} {s t : Nat} {last : Option Nat} {x : Res}, w.fnOf noopFn = some .noop → (∀ sid ∈ (w.store s).subs, (w.sub sid).inv = noopFn) →
    run H k (.visit s t last) w = some (x, w1) → ∃ A, w1.log = w.log ++ A ∧ ∀ e ∈ A, (∃ sid, e = .call (.inv t sid) noopFn []) ∨ ∃ sid x, e = .enq t sid x := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w w1 s t last x hf hi h
    have C : ∀ {j sid : Nat} {w2 : World} {x : Res}, run H j (.call (.inv t sid) noopFn []) w = some (x, w2) → w2 = w.note (.call (.inv t sid) noopFn []) := by
      intro j sid w2 x h
      obtain ⟨j, w3, rfl, h1, h2⟩ := call_inv h
      rcases h1 with ⟨h1, _⟩ | ⟨g, h1, h3⟩
      · rw [hf] at h1; cases h1
      · rw [hf] at h1; cases h1
        cases j with
        | zero => cases h3
        | succ j =>
          simp only [run, step] at h3; cases h3
          rcases h2 with ⟨_, _, h⟩ | ⟨_, h, _⟩
          · exact h
          · cases h
    rcases visit_inv h with ⟨_, _, rfl⟩ | ⟨sid, j, ns, hj, h⟩
    · exact ⟨[], by simp, by simp⟩
    · have m : sid ∈ (w.store s).subs := List.mem_of_find?_eq_some ns
      rw [hi sid m] at h
      rcases h with ⟨e, h, _⟩ | ⟨y, w2, h, h2⟩
      · rw [C h]; exact ⟨_, rfl, by simp⟩
      · have := C h; subst this
        obtain ⟨A, a1, a2⟩ := ih j hj (w := (w.note (.call (.inv t sid) noopFn [])).push t sid (w.store s).value) hf hi h2
        refine ⟨.call (.inv t sid) noopFn [] :: .enq t sid (w.store s).value :: A, by rw [a1]; simp [World.push, World.note], fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl ⟨_, rfl⟩
        · rcases List.mem_cons.1 he with rfl | he
          · exact .inr ⟨_, _, rfl⟩
          · exact a2 e he

/-- lib.store.writable.set, lib.store.writable.order, for subscribers without invalidate callbacks (`subscribe(run)`), whatever the run callbacks do: `set` stores `v` and calls the run callback of every subscriber with `v`, in the order in which they
    subscribed, once for each subscription, before it returns. (`set` during a delivery: `nested_set`, `outermost_set`.) -/
theorem set_plain {s : Nat} {v : Val} (R : Reach w) (h : run H k (.set s v) w = some (r, w')) (ne : safeEq (w.store s).value v = false) (st : (w.store s).stop ≠ none) (q : w.queue = [])
    (hi : ∀ sid ∈ (w.store s).subs, (w.sub sid).inv = noopFn) {l : List Ev} (hl : w'.log = w.log ++ l) (c : Calm l) :
    r = .ok .undef ∧ ofSet w.log.length (dels l) = (w.store s).subs.map (fun sid => (sid, v)) ∧
      ∀ sid f a, Ev.call (.deliver w.log.length sid) f a ∈ l → f = (w.sub sid).run ∧ a = [v] := by
  obtain ⟨ro, A, B, h1, ⟨j, x, w1, h2, h3⟩, h4, _, _, h7, _, _, h8, _⟩ := set_notifies R h ne st (fun m hm => by rw [hl] at hm; cases seg_eq hm; exact c)
  have hs : s < w.nstore := by
    rcases Nat.lt_or_ge s w.nstore with h | h
    · exact h
    · exact absurd (R.inv.unborn s h).2 st
  have s1 : Step 0 0 w (w.write s v) := .write s v hs ne
  have hsub : ((w.write s v).store s).subs = (w.store s).subs := by simp [World.write]
  obtain ⟨A', a1, a2⟩ := visit_plain j (noop_fn (R.steps (.one s1))) (by rw [hsub]; exact hi) h2
  have : A' = A := by
    rw [h3] at a1; simp [World.write] at a1; exact a1.symm
  subst this
  have sp := s1.inv R.inv
  have R1 : Reach w1 := R.steps ((Steps.one s1).trans ((run_steps (b := 0) (n := 0) j _ sp (Nat.zero_le _) (Nat.zero_le _) (by
    have := visit_pre (b := 0) (n := 0) (v := v) R.inv (Nat.zero_le _) st; exact this) h2)))
  obtain ⟨⟨v0, m0⟩, _⟩ := R.inv.made s hs
  have Q := quiet_notifies (s := s) (v := v) (l := w.log) (A := A') (by rw [← h3]; exact R1.inv.legal) h4
    (fun x hm => by rcases a2 _ hm with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h) (fun _ _ _ hm => by rcases a2 _ hm with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h)
    (fun _ hm => by rcases a2 _ hm with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h) ⟨_, _, _, _, m0⟩ (by rw [(R.inv.view s).2.1]; exact R.inv.sorted s)
  rw [(R.inv.view s).2.1] at Q
  have el : l = .wrote s v :: (A' ++ B) := by rw [hl] at h1; exact seg_eq h1
  have E : ofSet w.log.length (dels l) = (w.store s).subs.map (fun sid => (sid, v)) := by
    have : dels l = dels A' ++ dels B := by rw [el]; show dels (A' ++ B) = _; rw [dels_append]
    rw [this, ofSet_append, h8 q, Q]
    have : ofSet w.log.length (dels A') = [] := ofSet_nil fun sid v hm => by
      obtain ⟨f, a, hm, _⟩ := mem_dels.1 hm; exact h7 _ _ _ hm
    rw [this, List.nil_append]
  refine ⟨ro, E, fun sid f a hm => ?_⟩
  have R' : Reach w' := R.steps (run_steps (b := 0) (n := 0) k (.set s v) R.inv (Nat.zero_le _) (Nat.zero_le _) hs h)
  have hd : (sid, arg a 0) ∈ ofSet w.log.length (dels l) := mem_ofSet.2 (mem_dels.2 ⟨f, a, hm, rfl⟩)
  rw [E] at hd
  obtain ⟨sid', m1, e⟩ := List.mem_map.1 hd
  have e3 := (Prod.mk.inj e).2
  rw [(Prod.mk.inj e).1] at m1
  obtain ⟨p, p2, e2⟩ := List.append_of_mem (show Ev.call (.deliver w.log.length sid) f a ∈ w'.log by rw [hl]; exact List.mem_append_right _ hm)
  obtain ⟨s', i, v', h5, _, ha⟩ := R'.inv.legal.at e2
  have h6 := R'.inv.joinLt s' sid f i (by rw [e2]; exact List.mem_append_left _ h5)
  have g := (run_steps (b := 0) (n := 0) k _ R.inv (Nat.zero_le _) (Nat.zero_le _) (show Pre 0 0 w (.set s v) from hs) h).grow
  rw [g.sub _ (R.inv.mem s _ m1).1] at h6
  refine ⟨by rw [h6.2], ?_⟩
  subst ha; have e3 : v = v' := by simpa [arg] using e3
  rw [e3]

/-! ## Invalidate callbacks -/

/-- lib.store.writable.invalidate, lib.store.writable.invalidate-set: the value of a notification is the last value that was written to the store before the notification was enqueued, which is after the invalidate callback of the subscriber returned (`delivery_origin`):
    when invalidate callbacks set the store again, the subscribers from that one on get the later value. With `set_notifies`, these are the values that the outer set delivers. -/
theorem notified_value {l a1 a2 c : List Ev} {s t sid : Nat} {f i x z : Val} (L : Legal l) (h : l = a1 ++ .wrote s z :: a2 ++ .enq t sid x :: c) (hj : Ev.join s sid f i ∈ l) (hm : ∃ v x y z, Ev.made s v x y z ∈ a1)
    (hn : ∀ v, Ev.wrote s v ∉ a2) : x = z := by
  obtain ⟨s', r, i', h1, _, h3, _⟩ := L.at h
  obtain ⟨rfl, _, _⟩ := join_unique L hj (by rw [h]; exact List.mem_append_left _ h1)
  obtain ⟨v0, x0, y0, z0, hm⟩ := hm
  rw [h3, look_cons, look_val hn, look_snoc]
  · simp [View.next]
  · intro v0' x0' y0' z0' hm'
    exact made_once L (a := a1 ++ [.wrote s z]) (c := a2 ++ .enq t sid x :: c) (by rw [h]; simp) (List.mem_append_left _ hm) v0' x0' y0' z0' (List.mem_append_left _ hm')

/-- lib.store.writable.invalidate-unsubscribe: a subscriber that leaves before the set `t` called its invalidate callback is never invalidated, enqueued or called by that set, in the whole program. (In particular if an invalidate callback of the set calls the unsubscriber.) -/
theorem left_not_notified {l a c : List Ev} {s sid t : Nat} (L : Legal l) (h : l = a ++ .leave s sid :: c) (hn : ∀ f x, Ev.call (.inv t sid) f x ∉ a) :
    (∀ f x, Ev.call (.inv t sid) f x ∉ l) ∧ (∀ x, Ev.enq t sid x ∉ l) ∧ ∀ f x, Ev.call (.deliver t sid) f x ∉ l := by
  have h1 : ∀ f x, Ev.call (.inv t sid) f x ∉ l := by
    intro f x hm
    rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hn _ _ hm
    · have hm := (List.mem_cons.1 hm).resolve_left (by simp)
      obtain ⟨c1, c2, rfl⟩ := List.append_of_mem hm
      obtain ⟨m1, _⟩ := L.at h
      obtain ⟨f0, i0, j0⟩ := has_joined _ m1
      have e : l = (a ++ .leave s sid :: c1) ++ .call (.inv t sid) f x :: c2 := by rw [h]; simp
      obtain ⟨_, s', r, v, j1, m2, _⟩ := L.at e
      obtain ⟨rfl, _, _⟩ := join_unique L (by rw [h]; exact List.mem_append_left _ j0 : Ev.join s sid f0 i0 ∈ l) (by rw [e]; exact List.mem_append_left _ j1)
      have L2 : Legal ((a ++ [.leave s sid]) ++ c1) := by
        have : Legal ((a ++ .leave s sid :: c1) ++ .call (.inv t sid) f x :: c2) := by rw [← e]; exact L
        simpa using this.left
      have := no_return (a := a ++ [.leave s sid]) (s := s) (sid := sid) (List.mem_append_left _ j0) (by rw [look_snoc]; simp [View.next]) c1 L2
      exact this (by simpa using m2)
  have h2 : ∀ x, Ev.enq t sid x ∉ l := by
    intro x hm
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    obtain ⟨_, _, _, _, h3, _⟩ := L.at e
    exact h1 _ _ (by rw [e]; exact List.mem_append_left _ h3)
  refine ⟨h1, h2, fun f x hm => ?_⟩
  obtain ⟨p, q, e⟩ := List.append_of_mem hm
  obtain ⟨_, _, v, _, h3, _⟩ := L.at e
  exact h2 _ (by rw [e]; exact List.mem_append_left _ h3)

/-- lib.store.queue.snapshot: a subscriber that joins when the set `t` has done with step 6 (in `B` of `set_notifies`) gets no notification of the set `t`. -/
theorem late_not_notified {l a B : List Ev} {s sid t : Nat} {f i : Val} (L : Legal l) (h : l = a ++ B) (hB : ∀ sid x, Ev.enq t sid x ∉ B) (hj : Ev.join s sid f i ∈ B) :
    (∀ x, Ev.enq t sid x ∉ l) ∧ ∀ g x, Ev.call (.deliver t sid) g x ∉ l := by
  have h2 : ∀ x, Ev.enq t sid x ∉ l := by
    intro x hm
    rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
      obtain ⟨s3, r3, i3, h3, _⟩ := L.at (a := p) (e := .enq t sid x) (c := q ++ B) (by rw [h]; simp)
      obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hj
      exact (join_once L (a := p ++ .enq t sid x :: q ++ b1) (s := s) (sid := sid) (f := f) (i := i) (c := b2) (by rw [h]; simp) (s' := s3) (f' := r3) (i' := i3)).1 (by simp [h3])
    · exact hB _ _ hm
  refine ⟨h2, fun g x hm => ?_⟩
  obtain ⟨p, q, e⟩ := List.append_of_mem hm
  obtain ⟨_, _, v, _, h3, _⟩ := L.at e
  exact h2 _ (by rw [e]; exact List.mem_append_left _ h3)

/-- lib.store.writable.invalidate-subscribe: a subscriber that joins the store in step 6 of an outermost set (in `A` of `set_notifies`) and has not left when the step ends is called twice: in step 6 by its own `subscribe`, with the value of the store at that time (`subscribe_spec`),
    and in the delivery, once, by the set. Both values are `v` if the store is not written again in step 6. -/
theorem joined_during_set {s : Nat} {v : Val} (R : Reach w) (h : run H k (.set s v) w = some (r, w')) (ne : safeEq (w.store s).value v = false) (st : (w.store s).stop ≠ none) (q : w.queue = [])
    (c : ∀ l, w'.log = w.log ++ l → Calm l) :
    ∃ A B, w'.log = w.log ++ .wrote s v :: (A ++ B) ∧ (∀ sid f a, Ev.call (.deliver w.log.length sid) f a ∉ A) ∧ ∀ sid f i, Ev.join s sid f i ∈ A → sid ∈ (look (w.log ++ .wrote s v :: A) s).subs →
      ∃ y x, Ev.call (.first sid) f [y] ∈ A ∧ (∀ g a, Ev.call (.first sid) g a ∉ B) ∧ Ev.call (.deliver w.log.length sid) f [x] ∈ B ∧ (∀ x', (sid, x') ∈ ofSet w.log.length (dels B) → x' = x) ∧
        (ofSet w.log.length (dels B)).Nodup ∧ ((∀ z, Ev.wrote s z ∉ A) → y = v ∧ x = v) := by
  have hs : s < w.nstore := by
    rcases Nat.lt_or_ge s w.nstore with h | h
    · exact h
    · exact absurd (R.inv.unborn s h).2 st
  obtain ⟨_, A, B, h1, _, h4, h5, _, h7, _, hJ, h8, _⟩ := set_notifies R h ne st c
  have R' : Reach w' := R.steps (run_steps (b := 0) (n := 0) k (.set s v) R.inv (Nat.zero_le _) (Nat.zero_le _) hs h)
  have L := R'.inv.legal
  obtain ⟨⟨v0, m0⟩, _⟩ := R.inv.made s hs
  refine ⟨A, B, h1, h7, fun sid f i hj hm => ?_⟩
  have hjl : Ev.join s sid f i ∈ w'.log := by rw [h1]; simp [hj]
  obtain ⟨args, hf⟩ := hJ _ _ _ _ hj
  obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hf
  obtain ⟨s', i', j1, rfl, no⟩ := L.at (a := w.log ++ .wrote s v :: A1) (e := .call (.first sid) f args) (c := A2 ++ B) (by rw [h1]; simp)
  have j1 : Ev.join s' sid f i' ∈ w'.log := by
    rw [h1]
    rcases List.mem_append.1 j1 with h | h
    · exact List.mem_append_left _ h
    · have h := (List.mem_cons.1 h).resolve_left (by simp)
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))
  obtain ⟨rfl, _, _⟩ := join_unique L hjl j1
  obtain ⟨x, hx⟩ := h4 sid hm
  have hd : (sid, x) ∈ ofSet w.log.length (dels B) := by rw [h8 q]; exact mem_ofSet.2 (mem_enqs.2 hx)
  obtain ⟨g, a, hg, e⟩ := mem_dels.1 (mem_ofSet.1 hd)
  obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hg
  obtain ⟨s2, i2, v2, j2, _, rfl⟩ := L.at (a := w.log ++ .wrote s v :: ((A1 ++ .call (.first sid) f [(look (w.log ++ .wrote s v :: A1) s).val] :: A2) ++ B1)) (e := .call (.deliver w.log.length sid) g a) (c := B2) (by rw [h1]; simp)
  have j2 : Ev.join s2 sid g i2 ∈ w'.log := by
    rw [h1]
    rcases List.mem_append.1 j2 with h | h
    · exact List.mem_append_left _ h
    · have h := (List.mem_cons.1 h).resolve_left (by simp)
      refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨_, rfl, _⟩ := join_unique L hjl j2
  have e : x = v2 := by simpa [arg] using e
  subst e
  have so : ((ofSet w.log.length (enqs (A1 ++ .call (.first sid) f [(look (w.log ++ .wrote s v :: A1) s).val] :: A2))).map (·.1)).Pairwise (· < ·) := by
    have := notified_sorted L w.log.length
    rw [h1] at this
    have e : enqs (w.log ++ .wrote s v :: ((A1 ++ .call (.first sid) f [(look (w.log ++ .wrote s v :: A1) s).val] :: A2) ++ (B1 ++ .call (.deliver w.log.length sid) f [x] :: B2))) =
        enqs w.log ++ (enqs (A1 ++ .call (.first sid) f [(look (w.log ++ .wrote s v :: A1) s).val] :: A2) ++ enqs (B1 ++ .call (.deliver w.log.length sid) f [x] :: B2)) := by
      rw [enqs_append, ← enqs_append (A1 ++ _ :: A2)]; rfl
    rw [e, ofSet_append, ofSet_append, List.map_append, List.map_append, List.pairwise_append, List.pairwise_append] at this
    exact this.2.1.1
  refine ⟨_, x, hf, fun g a hg => ?_, hg, fun x' hx' => ?_, ?_, fun nw => ⟨?_, ?_⟩⟩
  · obtain ⟨b1, b2, e⟩ := List.append_of_mem hg
    obtain ⟨_, _, _, _, no⟩ := L.at (a := w.log ++ .wrote s v :: ((A1 ++ .call (.first sid) f [(look (w.log ++ .wrote s v :: A1) s).val] :: A2) ++ b1)) (e := .call (.first sid) g a) (c := b2) (by rw [h1, e]; simp)
    exact no f [(look (w.log ++ .wrote s v :: A1) s).val] (by simp)
  · rw [h8 q] at hx' hd
    -- the pairs of a list with increasing first components
    have F : ∀ {l : List (Nat × Val)}, (l.map (·.1)).Pairwise (· < ·) → ∀ {a : Nat} {b c : Val}, (a, b) ∈ l → (a, c) ∈ l → b = c := by
      intro l; induction l with
      | nil => intro _ _ _ _ h; cases h
      | cons p l ih =>
        intro hp a b c h1 h2
        simp only [List.map_cons, List.pairwise_cons] at hp
        rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
        · rw [← e1] at e2; cases e2; rfl
        · rw [← e1] at hp; exact absurd (hp.1 a (List.mem_map.2 ⟨_, h2, rfl⟩)) (Nat.lt_irrefl _)
        · rw [← e2] at hp; exact absurd (hp.1 a (List.mem_map.2 ⟨_, h1, rfl⟩)) (Nat.lt_irrefl _)
        · exact ih hp.2 h1 h2
    exact F so hx' hd
  · rw [h8 q]
    refine List.Pairwise.imp ?_ (List.pairwise_map.1 so)
    intro a b h e; subst e; exact Nat.lt_irrefl _ h
  · have mk : ∀ v' x y z, Ev.made s v' x y z ∉ A1 := by
      intro v' x' y' z' hm'
      exact made_once L (a := w.log) (c := .wrote s v :: _) h1 m0 v' x' y' z' (by simp [hm'])
    rw [look_cons, look_val (fun z h => nw z (List.mem_append_left _ h)) mk, look_snoc]; simp [View.next]
  · obtain ⟨p, p2, e⟩ := List.append_of_mem hx
    refine notified_value (t := w.log.length) (sid := sid) (L := L) (a1 := w.log) (a2 := p) (c := p2 ++ (B1 ++ .call (.deliver w.log.length sid) f [x] :: B2)) (by rw [h1, e]; simp) hjl ⟨_, _, _, _, m0⟩ fun z h => nw z (by rw [e]; exact List.mem_append_left _ h)

/-! ## Stores without subscribers -/

/-- lib.store.writable.idle-set: `set` on a store without subscribers calls nothing (in particular not start), in every state, also while the stop function runs; it stores the value unless it equals the current one (`same_value`: then they differ at most in the sign of 0).
    `update` calls its argument and does the same (`update_spec`). The next subscriber gets that value: `subscribe_spec` with `first_value`. -/
theorem idle_set {s : Nat} {v : Val} (h : run H k (.set s v) w = some (r, w')) (h0 : (w.store s).subs = []) :
    r = .ok .undef ∧ (if safeEq (w.store s).value v then w' = w else w'.log = w.log ++ [.wrote s v] ∧ (w'.store s).value = v ∧ w'.queue = w.queue) ∧
      (w'.store s).subs = [] ∧ (w'.store s).stop = (w.store s).stop := by
  have none_left : ((w.write s v).store s).subs = [] := by simp [World.write, h0]
  rcases set_inv h with ⟨h1, h2, rfl⟩ | ⟨ne, ⟨_, h2, rfl⟩ | ⟨_, j, _, ⟨e, hv, _⟩ | ⟨x, w1, hv, hd⟩⟩⟩
  · exact ⟨h2, by simp [h1], h0, rfl⟩
  · exact ⟨h2, by simp [ne, World.write], none_left, by simp [World.write]⟩
  · rcases visit_inv hv with ⟨_, h3, _⟩ | ⟨sid, _, h3, _⟩
    · cases h3
    · rw [none_left] at h3; cases h3
  · rcases visit_inv hv with ⟨_, _, rfl⟩ | ⟨sid, _, h3, _⟩
    · rcases hd with ⟨q, hd⟩ | ⟨_, h2, rfl⟩
      · rcases drain_inv hd with ⟨_, h2, rfl⟩ | ⟨t, sid, y, _, h3, _⟩
        · exact ⟨h2, by simp [ne, World.write, q], none_left, by simp [World.write]⟩
        · simp [World.write, q] at h3
      · exact ⟨h2, by simp [ne, World.write], none_left, by simp [World.write]⟩
    · rw [none_left] at h3; cases h3

/-- lib.store.writable.idle-set, lib.store.writable.start-set: the value of the first call of a run callback, where `S` are the events of the start function (`subscribe_spec`): the last value written during `S`, or the value that the store had if there is none. -/
theorem first_value (R : Reach w) {s : Nat} {f i : Val} (hs : s < w.nstore) {S : List Ev} (L : Legal (w.log ++ .join s w.nsub f i :: S)) :
    ((∀ z, Ev.wrote s z ∉ S) → (look (w.log ++ .join s w.nsub f i :: S) s).val = (w.store s).value) ∧
    ∀ S1 z S2, S = S1 ++ .wrote s z :: S2 → (∀ z, Ev.wrote s z ∉ S2) → (look (w.log ++ .join s w.nsub f i :: S) s).val = z := by
  obtain ⟨⟨v0, m0⟩, _⟩ := R.inv.made s hs
  have mk : ∀ v' x y z, Ev.made s v' x y z ∉ S := fun v' x y z hm => made_once L (a := w.log) (c := .join s w.nsub f i :: S) rfl m0 v' x y z (List.mem_cons_of_mem _ hm)
  refine ⟨fun nw => ?_, fun S1 z S2 e nw => ?_⟩
  · rw [look_cons, look_val nw mk, look_snoc, ← (R.inv.view s).1]; simp [View.next]
  · subst e
    have : w.log ++ .join s w.nsub f i :: (S1 ++ .wrote s z :: S2) = ((w.log ++ .join s w.nsub f i :: S1) ++ [.wrote s z]) ++ S2 := by simp
    rw [this, look_val nw (fun v x y z h => mk v x y z (by simp [h])), look_snoc]; simp [View.next]

/-! ## Unsubscribers -/

/-- The record of an unsubscriber is not subscribed after a call of the unsubscriber ended, normally or with an exception, in any later state of the program. -/
theorem unsub_gone {s sid : Nat} (R : Reach w) (hf : FnOK w (.unsub s sid)) (h : run H k (.unsub s sid) w = some (r, w')) {w2 : World} (later : Steps 0 0 w' w2) :
    Reach w2 ∧ sid ∉ (w2.store s).subs := by
  have st := run_steps (b := 0) (n := 0) k _ R.inv (Nat.zero_le _) (Nat.zero_le _) (show Pre 0 0 w (.unsub s sid) from hf) h
  have R2 : Reach w2 := (R.steps st).steps later
  obtain ⟨p1, p2, f0, x0, p3⟩ := hf
  have j0 := R.inv.joined sid p1
  rw [p2] at j0
  refine ⟨R2, ?_⟩
  · rw [← (R2.inv.view s).2.1]
    by_cases m : sid ∈ (w.store s).subs
    · have : ∃ c, w2.log = (w.log ++ [.leave s sid]) ++ c := by
        obtain ⟨c2, h2⟩ := later.grow.log
        have lv : (w.leave s sid).log = w.log ++ [.leave s sid] := by simp [World.leave, m]
        rcases unsub_inv h with ⟨_, _, rfl⟩ | ⟨_, ⟨_, _, rfl⟩ | ⟨f, j, _, _, ⟨_, h3, _⟩ | ⟨x, w1, h3, _, rfl⟩⟩⟩
        · exact ⟨c2, by rw [h2, lv]⟩
        · exact ⟨c2, by rw [h2, lv]⟩
        · obtain ⟨l, h4, _⟩ := run_fifo j _ h3
          exact ⟨l ++ c2, by rw [h2, h4, lv, List.append_assoc]⟩
        · obtain ⟨l, h4, _⟩ := run_fifo j _ h3
          exact ⟨l ++ [.stopped s (!(w1.store s).subs.isEmpty)] ++ c2, by rw [h2]; simp only [World.halt]; rw [h4, lv]; simp only [List.append_assoc]⟩
      obtain ⟨c, hc⟩ := this
      rw [hc]
      exact no_return (List.mem_append_left _ j0) (by rw [look_snoc]; simp [View.next]) c (by rw [← hc]; exact R2.inv.legal)
    · obtain ⟨c, hc⟩ := (st.trans later).grow.log
      rw [hc]
      exact no_return j0 (by rw [(R.inv.view s).2.1]; exact m) c (by rw [← hc]; exact R2.inv.legal)

/-- lib.store.writable.unsubscribe-idempotent: a call of an unsubscriber after an earlier call of it ended (normally or with an exception), in any later state of the program (`w2`). If the store has subscribers, or its [[Stop]] is null, the call does nothing: it returns `undefined`
    and the state is the same, so that nothing is called. Otherwise the last call of the stop function of the store has not returned: it is running, or it threw, or it is not callable (`stopping_iff`); then the call of the unsubscriber calls [[Stop]] again (sec-storesubscribe, step 6.b). -/
theorem unsubscribe_again {s sid : Nat} (R : Reach w) (hf : FnOK w (.unsub s sid)) (h : run H k (.unsub s sid) w = some (r, w')) {w2 : World} (later : Steps 0 0 w' w2)
    {H' : Nat → List Val → List Ev → Code} :
    ((w2.store s).subs ≠ [] ∨ (w2.store s).stop = none → ∀ j, run H' (j + 1) (.unsub s sid) w2 = some (.ok .undef, w2)) ∧
    ∀ f, (w2.store s).subs = [] → (w2.store s).stop = some f → (look w2.log s).stopping = true ∧
      ∀ j r3 w3, run H' j (.unsub s sid) w2 = some (r3, w3) → ∃ l, w3.log = w2.log ++ .call (.stop s) f [] :: l := by
  obtain ⟨R2, gone⟩ := unsub_gone R hf h later
  have same : w2.leave s sid = w2 := by simp [World.leave, gone]
  refine ⟨fun hc j => ?_, fun f h0 hst => ⟨R2.inv.idle s (by rw [hst]; simp) h0, fun j r3 w3 h3 => ?_⟩⟩
  · simp only [run, step]
    rw [same]
    split
    · next h0 =>
      rcases hc with hc | hc
      · exact absurd h0 hc
      · rw [hc]
    · rfl
  · have key : ∀ {m : Nat} {x : Res} {w4 : World}, run H' m (.call (.stop s) f []) w2 = some (x, w4) → ∃ l, w4.log = w2.log ++ .call (.stop s) f [] :: l := by
      intro m x w4 h4
      obtain ⟨j, w5, _, h5, h6⟩ := call_inv h4
      have : ∃ l, w5.log = w2.log ++ .call (.stop s) f [] :: l := by
        rcases h5 with ⟨_, _, rfl⟩ | ⟨g, _, h5⟩
        · exact ⟨[], rfl⟩
        · obtain ⟨l, h7, _⟩ := run_fifo j _ h5
          exact ⟨l, by rw [h7]; simp [World.note]⟩
      obtain ⟨l, hl⟩ := this
      rcases h6 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨l, hl⟩
      · exact ⟨l ++ [.threw (.stop s)], by simp [World.note, hl]⟩
    have u := unsub_inv h3
    rw [same] at u
    rcases u with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨g, m, h1, _, h4⟩⟩
    · exact absurd h0 h1
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
      rcases h4 with ⟨e, h4, _⟩ | ⟨x, w1, h4, _, rfl⟩
      · exact key h4
      · obtain ⟨l, hl⟩ := key h4
        exact ⟨l ++ [.stopped s (!(w1.store s).subs.isEmpty)], by simp [World.halt, hl]⟩

/-- lib.store.writable.unsubscribe-idempotent: the first part of `unsubscribe_again`, for a store of which no call of the stop function is running or threw (`stopping_iff`): a further call of an unsubscriber does nothing. -/
theorem unsubscribe_idempotent {s sid : Nat} (R : Reach w) (hf : FnOK w (.unsub s sid)) (h : run H k (.unsub s sid) w = some (r, w')) {w2 : World} (later : Steps 0 0 w' w2)
    (hs : (look w2.log s).stopping = false) {H' : Nat → List Val → List Ev → Code} {j : Nat} : run H' (j + 1) (.unsub s sid) w2 = some (.ok .undef, w2) := by
  have U := unsubscribe_again R hf h later (H' := H')
  refine U.1 ?_ j
  by_cases h0 : (w2.store s).subs = []
  · cases e : (w2.store s).stop with
    | none => exact .inr rfl
    | some f => have := (U.2 f h0 e).1; rw [hs] at this; cases this
  · exact .inl h0

/-- lib.store.writable.stop-result: the function that `subscribe_spec` stored after start returned `y` is `stopOr y` (`stop_started`: [[Stop]] is that of the last `started` event). It is the function that does nothing exactly for the falsy values,
    `undefined`, `null`, `false`, 0, -0, `NaN` and the empty string (and for that function itself), and `y` for every other value. -/
theorem stopOr_spec (y : Val) : (stopOr y = noopFn ↔ y ∈ [.undef, .null, .bool false, .num 0, .negz, .nan, .str "", noopFn]) ∧
    (y ∉ [.undef, .null, .bool false, .num 0, .negz, .nan, .str ""] → stopOr y = y) := by
  cases y with
  | bool b => cases b <;> simp [stopOr, Pkg20StdlibReactivity08.Objects.toBool, noopFn]
  | num n => by_cases h : n = 0 <;> simp [stopOr, Pkg20StdlibReactivity08.Objects.toBool, noopFn, h]
  | str x => by_cases h : x = "" <;> simp [stopOr, Pkg20StdlibReactivity08.Objects.toBool, noopFn, h]
  | _ => simp [stopOr, Pkg20StdlibReactivity08.Objects.toBool, noopFn]

/-- lib.store.writable.stop-result: the call of the unsubscriber of the last subscriber. If start returned a falsy value (`stopOr_spec`), no function of user code is called: the events are the removal, the call of the function that does nothing, and [[Stop]] is null again. If [[Stop]] is
    a value that is not callable, the call throws a `TypeError`. -/
theorem last_unsubscribe {s sid : Nat} {f : Val} (R : Reach w) (h0 : (w.store s).subs = [sid]) (hst : (w.store s).stop = some f) (h : run H k (.unsub s sid) w = some (r, w')) :
    (f = noopFn → r = .ok .undef ∧ w'.log = w.log ++ [.leave s sid, .call (.stop s) noopFn [], .stopped s false] ∧ (w'.store s).stop = none) ∧ (w.fnOf f = none → r = .err .typeError) := by
  have lv : ((w.leave s sid).store s).subs = [] := by simp [World.leave, h0]
  have hfn : ∀ g, (w.leave s sid).fnOf g = w.fnOf g := by intro g; unfold World.leave; split <;> cases g <;> rfl
  rcases unsub_inv h with ⟨h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨f', j, h1, hj, h2⟩⟩
  · exact absurd lv h1
  · rw [hst] at h1; cases h1
  · rw [hst] at h1; cases h1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      have N := noop_fn R
      have C : ∀ {x : Res} {w1 : World}, run H j (.call (.stop s) noopFn []) (w.leave s sid) = some (x, w1) → x = .ok .undef ∧ w1 = (w.leave s sid).note (.call (.stop s) noopFn []) := by
        intro x w1 h
        obtain ⟨j, w3, rfl, h1, h2⟩ := call_inv h
        rw [hfn, N] at h1
        rcases h1 with ⟨h1, _⟩ | ⟨g, h1, h3⟩
        · cases h1
        · cases h1
          cases j with
          | zero => cases h3
          | succ j =>
            simp only [run, step] at h3; cases h3
            rcases h2 with ⟨_, _, h⟩ | ⟨_, h, _⟩
            · exact ⟨rfl, h⟩
            · cases h
      rcases h2 with ⟨e, h2, _⟩ | ⟨x, w1, h2, rfl, rfl⟩
      · cases (C h2).1
      · obtain ⟨_, rfl⟩ := C h2
        refine ⟨rfl, ?_, by simp [World.halt]⟩
        simp [World.halt, World.note, World.leave, h0]
    · have C : ∀ {x : Res} {w1 : World}, run H j (.call (.stop s) f []) (w.leave s sid) = some (x, w1) → x = .err .typeError := by
        intro x w1 h
        obtain ⟨j, w3, rfl, h1, h2⟩ := call_inv h
        rw [hfn, e] at h1
        rcases h1 with ⟨_, h1, _⟩ | ⟨g, h1, h3⟩
        · exact h1
        · cases h1
      rcases h2 with ⟨e, h2, rfl⟩ | ⟨x, w1, h2, _⟩
      · exact C h2
      · cases C h2

end Pkg20StdlibReactivity09
end SvelteStdlib
