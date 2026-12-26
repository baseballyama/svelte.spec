/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: the store notification queue
  (sec-store-notification-queue) during a run: `run_fifo`. No invariant is needed for it.
-/
import SvelteStdlib.Pkg20StdlibReactivity09Run

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Store (upd)

variable {H : Nat → List Val → List Ev → Code} {k : Nat} {w w' : World} {r : Res}

/-- The notifications that were enqueued: the set, the subscriber record and the value. -/
def enqs (l : List Ev) : List (Nat × Nat × Val) := l.filterMap fun
  | .enq t sid v => some (t, sid, v)
  | _ => none

/-- The notifications that were delivered: the set, the subscriber record, and the argument of its run callback. -/
def dels (l : List Ev) : List (Nat × Nat × Val) := l.filterMap fun
  | .call (.deliver t sid) _ args => some (t, sid, arg args 0)
  | _ => none

/-- No start, stop, invalidate or run callback that the algorithms called (except the run callback that `subscribe` calls itself) threw. What a store does
    after such an exception is implementation-defined (sec-store-notification-queue, sec-storesubscribe). -/
def Calm (l : List Ev) : Prop := ∀ e ∈ l, match e with
  | .threw (.start _) | .threw (.stop _) | .threw (.inv _ _) | .threw (.deliver _ _) => False
  | _ => True

/-- Every subscriber that joined got the call of its own `subscribe`. -/
def Joined (l : List Ev) : Prop := ∀ s sid f i, Ev.join s sid f i ∈ l → ∃ args, Ev.call (.first sid) f args ∈ l

@[simp] theorem enqs_append (l m : List Ev) : enqs (l ++ m) = enqs l ++ enqs m := by simp [enqs]
@[simp] theorem dels_append (l m : List Ev) : dels (l ++ m) = dels l ++ dels m := by simp [dels]
theorem calm_append {l m : List Ev} : Calm (l ++ m) ↔ Calm l ∧ Calm m := by simp [Calm, or_imp, forall_and]
theorem Joined.append {l m : List Ev} (h : Joined l) (g : Joined m) : Joined (l ++ m) := by
  intro s sid f i hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨a, h⟩ := h _ _ _ _ hm; exact ⟨a, List.mem_append_left _ h⟩
  · obtain ⟨a, h⟩ := g _ _ _ _ hm; exact ⟨a, List.mem_append_right _ h⟩

theorem mem_enqs {l : List Ev} {t sid : Nat} {v : Val} : (t, sid, v) ∈ enqs l ↔ Ev.enq t sid v ∈ l := by
  simp only [enqs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩; split at h <;> cases h; exact he
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_dels {l : List Ev} {t sid : Nat} {v : Val} : (t, sid, v) ∈ dels l ↔ ∃ f args, Ev.call (.deliver t sid) f args ∈ l ∧ v = arg args 0 := by
  simp only [dels, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩; split at h <;> cases h; exact ⟨_, _, he, rfl⟩
  · rintro ⟨f, args, h, rfl⟩; exact ⟨_, h, rfl⟩

/-- What the events `l` mean for the queue: during a delivery the queue grows by the notifications that are enqueued and nothing is delivered; outside a delivery everything
    that is enqueued is delivered, in the order in which it was enqueued. -/
def Fifo (q q' : List (Nat × Nat × Val)) (l : List Ev) : Prop :=
  (q ≠ [] → dels l = [] ∧ q' = q ++ enqs l) ∧ (q = [] → q' = [] ∧ dels l = enqs l)

theorem Fifo.trans {q q1 q2 : List (Nat × Nat × Val)} {l m : List Ev} (h : Fifo q q1 l) (g : Fifo q1 q2 m) : Fifo q q2 (l ++ m) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 hq
    obtain ⟨g1, g2⟩ := g.1 (by rw [h2]; simp [hq])
    simp [h1, g1, g2, h2]
  · obtain ⟨h1, h2⟩ := h.2 hq
    obtain ⟨g1, g2⟩ := g.2 h1
    simp [h2, g1, g2]

/-- Events that neither enqueue nor deliver. -/
theorem Fifo.quiet {q : List (Nat × Nat × Val)} {l : List Ev} (h1 : enqs l = []) (h2 : dels l = []) : Fifo q q l := by
  simp [Fifo, h1, h2]

/-- What a task does to the queue. -/
def Queued (q q' : List (Nat × Nat × Val)) (l : List Ev) : Task → Prop
  | .drain i => i ≤ q.length → q' = [] ∧ dels l = q.drop i ++ enqs l
  | .visit _ _ _ => q ++ enqs l = dels l ++ q' ∧ (q ≠ [] → dels l = [])
  | .call y f args => ∃ m, l = .call y f args :: m ∧ Fifo q q' m
  | _ => Fifo q q' l

def Critical : Why → Prop
  | .start _ | .stop _ | .inv _ _ | .deliver _ _ => True
  | _ => False

theorem calm_threw {y : Why} (hy : Critical y) {l : List Ev} (h : Ev.threw y ∈ l) : ¬ Calm l := by
  intro c; have := c _ h; cases y <;> simp_all [Critical]

theorem run_fifo (k : Nat) : ∀ {w w' : World} {r : Res} (task : Task), run H k task w = some (r, w') →
    ∃ l, w'.log = w.log ++ l ∧ (Calm l → Queued w.queue w'.queue l task ∧ Joined l) ∧ (∀ y f args e, task = .call y f args → r = .err e → Ev.threw y ∈ l) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w w' r task h
    -- a call that is not a delivery
    have C : ∀ {j : Nat} {w w' : World} {r : Res} {y : Why} {f : Val} {args : List Val}, j < k → run H j (.call y f args) w = some (r, w') → (∀ t sid, y ≠ .deliver t sid) →
        ∃ l, w'.log = w.log ++ l ∧ (Calm l → Fifo w.queue w'.queue l ∧ Joined l) ∧ (∀ e, r = .err e → Ev.threw y ∈ l) ∧ Ev.call y f args ∈ l := by
      intro j w w' r y f args hj h hy
      obtain ⟨l, h1, h2, h3⟩ := ih j hj _ h
      by_cases c : Calm l
      · obtain ⟨⟨m, rfl, q⟩, h2⟩ := h2 c
        refine ⟨_, h1, fun _ => ⟨?_, h2⟩, fun e he => h3 _ _ _ _ rfl he, List.mem_cons_self⟩
        refine Fifo.trans (l := [_]) (.quiet rfl ?_) q
        cases y <;> first | rfl | exact absurd rfl (hy _ _)
      · refine ⟨l, h1, fun c' => absurd c' c, fun e he => h3 _ _ _ _ rfl he, ?_⟩
        obtain ⟨j', w2, rfl, h4, h5⟩ := call_inv h
        have : ∃ m, w2.log = (w.log ++ [.call y f args]) ++ m := by
          rcases h4 with ⟨_, _, rfl⟩ | ⟨g, _, h4⟩
          · exact ⟨[], by simp [World.note]⟩
          · obtain ⟨m, h6, _⟩ := ih j' (by omega) _ h4; exact ⟨m, h6⟩
        obtain ⟨m, hm⟩ := this
        have : ∃ m, w'.log = (w.log ++ [.call y f args]) ++ m := by
          rcases h5 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨m, hm⟩
          · exact ⟨m ++ [.threw y], by simp only [World.note]; rw [hm]; simp⟩
        obtain ⟨m, hm⟩ := this
        have : l = .call y f args :: m := by
          rw [h1, List.append_assoc] at hm; exact List.append_cancel_left hm
        rw [this]; exact List.mem_cons_self
    -- two parts
    have T : ∀ {q q1 q2 : List (Nat × Nat × Val)} {l m : List Ev}, (Calm l → Fifo q q1 l ∧ Joined l) → (Calm m → Fifo q1 q2 m ∧ Joined m) → Calm (l ++ m) → Fifo q q2 (l ++ m) ∧ Joined (l ++ m) := by
      intro q q1 q2 l m h g c
      have c := calm_append.1 c
      exact ⟨(h c.1).1.trans (g c.2).1, (h c.1).2.append (g c.2).2⟩
    have N : ∀ {q : List (Nat × Nat × Val)}, Calm [] → Fifo q q [] ∧ Joined [] := fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩
    cases task with
    | call y f args =>
      obtain ⟨j, w2, rfl, h4, h5⟩ := call_inv h
      have : ∃ m, w2.log = (w.log ++ [.call y f args]) ++ m ∧ (Calm m → Fifo w.queue w2.queue m ∧ Joined m) := by
        rcases h4 with ⟨_, _, rfl⟩ | ⟨g, _, h4⟩
        · exact ⟨[], by simp [World.note], N⟩
        · obtain ⟨m, h6, h7, _⟩ := ih j (Nat.lt_succ_self _) _ h4; exact ⟨m, h6, h7⟩
      obtain ⟨m, h6, h7⟩ := this
      have J : ∀ {m : List Ev}, Joined m → Joined (.call y f args :: m) := by
        intro m h s sid f' i hm
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm
        · obtain ⟨a, h⟩ := h _ _ _ _ hm; exact ⟨a, List.mem_cons_of_mem _ h⟩
      rcases h5 with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · refine ⟨.call y f args :: m, by rw [h6]; simp, fun c => ?_, by simp⟩
        have c : Calm m := fun e he => c e (List.mem_cons_of_mem _ he)
        exact ⟨⟨m, rfl, (h7 c).1⟩, J (h7 c).2⟩
      · refine ⟨.call y f args :: (m ++ [.threw y]), by simp only [World.note]; rw [h6]; simp, fun c => ?_, fun y' _ _ _ e _ => by cases e; simp⟩
        have c : Calm (m ++ [.threw y]) := fun e he => c e (List.mem_cons_of_mem _ he)
        have := h7 (calm_append.1 c).1
        exact ⟨⟨_, rfl, this.1.trans (.quiet rfl rfl)⟩, J (this.2.append (by simp [Joined]))⟩
    | body g args =>
      cases k with
      | zero => cases h
      | succ j =>
        have ih := @ih j (Nat.lt_succ_self _)
        have D : ∀ {w w' : World} {r : Res} (task : Task), run H j task w = some (r, w') → (∀ q q' l, Queued q q' l task → Fifo q q' l) →
            ∃ l, w'.log = w.log ++ l ∧ (Calm l → Queued w.queue w'.queue l (.body g args) ∧ Joined l) ∧ (∀ y f args' e, Task.body g args = .call y f args' → r = .err e → Ev.threw y ∈ l) := by
          intro w w' r task h hq
          obtain ⟨l, h1, h2, _⟩ := ih task h
          exact ⟨l, h1, fun c => ⟨hq _ _ _ (h2 c).1, (h2 c).2⟩, by simp⟩
        cases g <;> simp only [run, step] at h
        case noop => cases h; exact ⟨[], by simp, N, by simp⟩
        case user => exact D _ h fun _ _ _ h => h
        case set => exact D _ h fun _ _ _ h => h
        case subscribe => exact D _ h fun _ _ _ h => h
        case unsub => exact D _ h fun _ _ _ h => h
        case update s =>
          rcases andThen_some h with ⟨e, h1, rfl⟩ | ⟨x, w1, h1, h2⟩
          · obtain ⟨l, a, b, _⟩ := C (Nat.lt_succ_self _) h1 (by simp); exact ⟨l, a, b, by simp⟩
          · obtain ⟨l, a, b, _⟩ := C (Nat.lt_succ_self _) h1 (by simp)
            obtain ⟨m, a', b', _⟩ := ih _ h2
            exact ⟨l ++ m, by rw [a', a, List.append_assoc], T b b', by simp⟩
    | code c =>
      cases k with
      | zero => cases h
      | succ j =>
        have ih := @ih j (Nat.lt_succ_self _)
        have next : ∀ {w1 : World} {c' : Code} (l : List Ev), w1.log = w.log ++ l → (Calm l → Fifo w.queue w1.queue l ∧ Joined l) → run H j (.code c') w1 = some (r, w') →
            ∃ l, w'.log = w.log ++ l ∧ (Calm l → Queued w.queue w'.queue l (.code c) ∧ Joined l) ∧ (∀ y f args e, Task.code c = .call y f args → r = .err e → Ev.threw y ∈ l) := by
          intro w1 c' l a b h
          obtain ⟨m, a', b', _⟩ := ih _ h
          exact ⟨l ++ m, by rw [a', a, List.append_assoc], T b b', by simp⟩
        cases c <;> simp only [run, step] at h
        case ret => cases h; exact ⟨[], by simp, N, by simp⟩
        case throw => cases h; exact ⟨[], by simp, N, by simp⟩
        case call f args c =>
          split at h
          · cases h
          · next r1 w1 e =>
            obtain ⟨l, a, b, _⟩ := C (Nat.lt_succ_self _) e (by simp)
            exact next l a b h
        case writable v start c => exact next (w1 := (w.writable v start).2) [.made w.nstore v (if start = .undef then noopFn else start) (.obj w.next) (.obj (w.next + 1))] rfl (fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩) h
        case readable v start c => exact next (w1 := (w.readable v start).2) [.made w.nstore v (if start = .undef then noopFn else start) (.obj w.next) (.obj (w.next + 1))] rfl (fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩) h
        case get => exact next [] (by simp) N h
        case own => exact next [] (by simp) N h
        case isFn => exact next [] (by simp) N h
        case fn n c => exact next (w1 := w.alloc ⟨[], some (.user n)⟩) [] (by simp [World.alloc]) N h
        case object c => exact next (w1 := w.alloc ⟨[], none⟩) [] (by simp [World.alloc]) N h
    | set s v =>
      have W : ∀ {q : List (Nat × Nat × Val)}, Calm [Ev.wrote s v] → Fifo q q [Ev.wrote s v] ∧ Joined [Ev.wrote s v] := fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩
      rcases set_inv h with ⟨_, _, rfl⟩ | ⟨ne, ⟨_, _, rfl⟩ | ⟨st, j, hj, h⟩⟩
      · exact ⟨[], by simp, N, by simp⟩
      · exact ⟨_, rfl, W, by simp⟩
      · rcases h with ⟨e, hv, rfl⟩ | ⟨x, w1, h, h2⟩
        · -- an invalidate callback threw
          obtain ⟨m, a, b, _⟩ := ih j hj _ hv
          have : ¬ Calm m := by
            have V : ∀ (i : Nat), i < k → ∀ {w w' : World} {e : Exn} (t : Nat) (last : Option Nat), run H i (.visit s t last) w = some (.err e, w') → ∀ m, w'.log = w.log ++ m → ¬ Calm m := by
              intro i
              induction i using Nat.strongRecOn with
              | ind i ih2 =>
                intro hi w w' e t last h m hm
                rcases visit_inv h with ⟨_, h, _⟩ | ⟨sid, j, ns, hj, h⟩
                · cases h
                · rcases h with ⟨e, h, _⟩ | ⟨x, w1, h, h2⟩
                  · obtain ⟨l, a, _, c, _⟩ := C (by omega) h (by simp)
                    rw [a] at hm; have := List.append_cancel_left hm; subst this
                    exact calm_threw (y := .inv t sid) trivial (c _ rfl)
                  · obtain ⟨l, a, _, _, _⟩ := C (by omega) h (by simp)
                    obtain ⟨l2, a2, _⟩ := ih j (by omega) _ h2
                    have := ih2 j hj (by omega) _ _ h2 _ a2
                    have e : m = l ++ ([.enq t sid (w1.store s).value] ++ l2) := by
                      rw [a2] at hm; simp only [World.push] at hm; rw [a] at hm
                      simp only [List.append_assoc] at hm ⊢; exact (List.append_cancel_left hm).symm
                    rw [e, calm_append, calm_append]; exact fun c => this c.2.2
            exact V j hj _ _ hv _ a
          exact ⟨.wrote s v :: m, by rw [a]; simp [World.write], fun c => absurd (fun e he => c e (List.mem_cons_of_mem _ he)) this, by simp⟩
        · obtain ⟨m, a, b, _⟩ := ih j hj _ h
          rcases h2 with ⟨q, h2⟩ | ⟨q, rfl, rfl⟩
          · obtain ⟨m2, a2, b2, _⟩ := ih j hj _ h2
            refine ⟨.wrote s v :: (m ++ m2), by rw [a2, a]; simp [World.write], fun c => ?_, by simp⟩
            have c := calm_append.1 (show Calm (m ++ m2) from fun e he => c e (List.mem_cons_of_mem _ he))
            obtain ⟨⟨b1, _⟩, j1⟩ := b c.1
            obtain ⟨b2, j2⟩ := b2 c.2
            obtain ⟨b3, b4⟩ := b2 (Nat.zero_le _)
            have q' : (w.write s v).queue = [] := q
            rw [q'] at b1; simp only [List.nil_append, List.drop_zero] at b1 b4
            refine ⟨⟨fun h => absurd q h, fun _ => ⟨b3, ?_⟩⟩, Joined.append (l := [_]) (by simp [Joined]) (j1.append j2)⟩
            show dels (m ++ m2) = enqs (m ++ m2)
            rw [dels_append, enqs_append, b4, b1, List.append_assoc]
          · refine ⟨.wrote s v :: m, by rw [a]; simp [World.write], fun c => ?_, by simp⟩
            obtain ⟨⟨b1, b2⟩, j1⟩ := b fun e he => c e (List.mem_cons_of_mem _ he)
            have b2 := b2 q
            refine ⟨⟨fun _ => ⟨b2, ?_⟩, fun h => absurd h q⟩, Joined.append (l := [_]) (by simp [Joined]) j1⟩
            rw [b2] at b1; exact b1.symm
    | visit s t last =>
      rcases visit_inv h with ⟨_, _, rfl⟩ | ⟨sid, j, ns, hj, h⟩
      · exact ⟨[], by simp, fun _ => ⟨by simp [Queued, enqs, dels], by simp [Joined]⟩, by simp⟩
      · rcases h with ⟨e, hv, rfl⟩ | ⟨x, w1, h, h2⟩
        · obtain ⟨l, a, b, c, _⟩ := C hj hv (by simp)
          exact ⟨l, a, fun c' => absurd c' (calm_threw (y := .inv t sid) trivial (c _ rfl)), by simp⟩
        · obtain ⟨l, a, b, c, _⟩ := C hj h (by simp)
          obtain ⟨m, a2, b2, _⟩ := ih j hj _ h2
          refine ⟨l ++ (.enq t sid (w1.store s).value :: m), by rw [a2]; simp only [World.push]; rw [a]; simp, fun c => ?_, by simp⟩
          have c := calm_append.1 c
          obtain ⟨b, j1⟩ := b c.1
          obtain ⟨⟨b3, b4⟩, j2⟩ := b2 fun e he => c.2 e (List.mem_cons_of_mem _ he)
          have b4 := b4 (by simp [World.push])
          have e1 : enqs (l ++ (.enq t sid (w1.store s).value :: m)) = enqs l ++ (t, sid, (w1.store s).value) :: enqs m := by rw [enqs_append]; rfl
          have e2 : dels (l ++ (.enq t sid (w1.store s).value :: m)) = dels l := by rw [dels_append]; show dels l ++ dels m = _; rw [b4]; simp
          simp only [World.push, List.append_assoc, b4, List.nil_append] at b3
          refine ⟨?_, j1.append (Joined.append (l := [_]) (by simp [Joined]) j2)⟩
          show w.queue ++ _ = _ ∧ (w.queue ≠ [] → _)
          rw [e1, e2, ← b3]
          by_cases q : w.queue = []
          · obtain ⟨b5, b6⟩ := b.2 q; rw [q, b5, b6]; simp
          · obtain ⟨b5, b6⟩ := b.1 q; rw [b5, b6]; simp
    | drain i =>
      rcases drain_inv h with ⟨q, _, rfl⟩ | ⟨t, sid, v, j, q, hj, h⟩
      · exact ⟨[], by simp, fun _ => ⟨fun hi => ⟨rfl, by simp [enqs, dels, List.getElem?_eq_none_iff.1 q]⟩, by simp [Joined]⟩, by simp⟩
      · rcases h with ⟨e, hv, rfl⟩ | ⟨x, w1, h, h2⟩
        · obtain ⟨l, a, b, c⟩ := ih j hj _ hv
          exact ⟨l, a, fun c' => absurd c' (calm_threw (y := .deliver t sid) trivial (c _ _ _ _ rfl rfl)), by simp⟩
        · obtain ⟨l, a, b, c⟩ := ih j hj _ h
          obtain ⟨m, a2, b2, _⟩ := ih j hj _ h2
          refine ⟨l ++ m, by rw [a2, a, List.append_assoc], fun c => ?_, by simp⟩
          have c := calm_append.1 c
          obtain ⟨⟨l', rfl, b'⟩, j1⟩ := b c.1
          obtain ⟨b2, j2⟩ := b2 c.2
          refine ⟨fun hi => ?_, j1.append j2⟩
          have lt := (List.getElem?_eq_some_iff.1 q).1
          have ne : w.queue ≠ [] := by intro h; rw [h] at lt; simp at lt
          obtain ⟨b5, b6⟩ := b'.1 ne
          obtain ⟨b7, b8⟩ := b2 (by rw [b6]; simp; omega)
          refine ⟨b7, ?_⟩
          have e1 : dels ((.call (.deliver t sid) (w.sub sid).run [v] :: l') ++ m) = (t, sid, v) :: (dels l' ++ dels m) := by rw [dels_append]; rfl
          have e2 : enqs ((.call (.deliver t sid) (w.sub sid).run [v] :: l') ++ m) = enqs l' ++ enqs m := by rw [enqs_append]; rfl
          rw [e1, e2, b5, b8, b6, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons lt]
          have := (List.getElem?_eq_some_iff.1 q).2
          rw [this]; simp
    | sub s f i =>
      have J : ∀ {l : List Ev} {args : List Val}, Joined l → Ev.call (.first w.nsub) f args ∈ l → Joined (.join s w.nsub f (invOr i) :: l) := by
        intro l args h hm s' sid f' i' h'
        rcases List.mem_cons.1 h' with h' | h'
        · cases h'; exact ⟨args, List.mem_cons_of_mem _ hm⟩
        · obtain ⟨a, h⟩ := h _ _ _ _ h'; exact ⟨a, List.mem_cons_of_mem _ h⟩
      have F : ∀ {q q' : List (Nat × Nat × Val)} {l : List Ev}, Fifo q q' l → Fifo q q' (.join s w.nsub f (invOr i) :: l) := fun h => h
      rcases sub_inv h with ⟨h0, e, j, hj, h1, rfl⟩ | ⟨w1, j, hj, h1, h2⟩
      · obtain ⟨l, a, b, c, _⟩ := C hj h1 (by simp)
        refine ⟨.join s w.nsub f (invOr i) :: l, by rw [a]; simp [World.join], fun c' => ?_, by simp⟩
        exact absurd (fun e he => c' e (List.mem_cons_of_mem _ he)) (calm_threw (y := .start s) trivial (c _ rfl))
      · have A : ∃ l, w1.log = w.log ++ .join s w.nsub f (invOr i) :: l ∧ (Calm l → Fifo w.queue w1.queue l ∧ Joined l) := by
          rcases h1 with ⟨h0, x, w0, h1, rfl⟩ | ⟨h0, rfl⟩
          · obtain ⟨l, a, b, c, _⟩ := C hj h1 (by simp)
            refine ⟨l ++ [.started s w.nsub (stopOr x)], by simp only [World.begin]; rw [a]; simp [World.join], fun c => ?_⟩
            have := b (calm_append.1 c).1
            exact ⟨this.1.trans (.quiet rfl rfl), this.2.append (by simp [Joined])⟩
          · exact ⟨[], rfl, N⟩
        obtain ⟨l, a, b⟩ := A
        rcases h2 with ⟨e, h2, rfl⟩ | ⟨x, w2, h2, _, rfl⟩
        all_goals
          obtain ⟨m, a2, b2, _, hm⟩ := C hj h2 (by simp)
          refine ⟨.join s w.nsub f (invOr i) :: (l ++ m), by first | (rw [a2, a]; simp) | (show w2.log = _; rw [a2, a]; simp), fun c => ?_, by simp⟩
          have := T b b2 fun e he => c e (List.mem_cons_of_mem _ he)
          exact ⟨F this.1, J this.2 (List.mem_append_right _ hm)⟩
    | unsub s sid =>
      have L : ∃ l, (w.leave s sid).log = w.log ++ l ∧ (w.leave s sid).queue = w.queue ∧ (Calm l → Fifo w.queue w.queue l ∧ Joined l) := by
        unfold World.leave; split
        · exact ⟨_, rfl, rfl, fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩⟩
        · exact ⟨[], by simp, rfl, N⟩
      obtain ⟨l, a, q, b⟩ := L
      rcases unsub_inv h with ⟨h0, _, rfl⟩ | ⟨h0, ⟨h1, _, rfl⟩ | ⟨f, j, h1, hj, h2⟩⟩
      · exact ⟨l, a, fun c => by show Fifo _ _ _ ∧ _; rw [q]; exact b c, by simp⟩
      · exact ⟨l, a, fun c => by show Fifo _ _ _ ∧ _; rw [q]; exact b c, by simp⟩
      · rcases h2 with ⟨e, h2, _⟩ | ⟨x, w1, h2, _, rfl⟩
        · obtain ⟨m, a2, b2, _⟩ := C hj h2 (by simp)
          rw [q] at b2
          exact ⟨l ++ m, by rw [a2, a, List.append_assoc], T b b2, by simp⟩
        · obtain ⟨m, a2, b2, _⟩ := C hj h2 (by simp)
          rw [q] at b2
          refine ⟨(l ++ m) ++ [.stopped s (!(w1.store s).subs.isEmpty)], by simp only [World.halt]; rw [a2, a]; simp, T (T b b2) fun _ => ⟨.quiet rfl rfl, by simp [Joined]⟩, by simp⟩

end Pkg20StdlibReactivity09
end SvelteStdlib
