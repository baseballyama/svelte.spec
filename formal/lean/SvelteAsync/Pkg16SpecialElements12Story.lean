/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: which events the operations add to the log, and the events of
  each boundary task (`Story`).
-/
import SvelteAsync.Pkg16SpecialElements12Act

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-! ## What the operations add to the log -/

/-- Events that are no step of a boundary task: runs and teardown functions of effects, exceptions that a boundary takes, and
    exceptions that leave an operation. -/
def Ev.quiet : Ev V X → Bool
  | .ran _ _ _ | .td _ _ | .took _ | .escaped _ => true
  | _ => false

/-- The task that an event queues. -/
def Ev.task : Ev V X → Option (Task X)
  | .took t => some t
  | _ => none

/-- The number of the task that an event belongs to. -/
def Ev.num : Ev V X → Option Nat
  | .ran _ _ _ | .td _ _ | .escaped _ => none
  | .took t => some t.n
  | .drop n | .trans n _ | .settled n _ | .onerror n _ _ _ _ _ | .shown n _ _ _ | .empty n | .raised n _ => some n

/-- From `s` to `s'` the log grows by `l`, whose events are quiet but for `o`, in this order; the tasks that it queues are at the
    end of the queue and have new numbers. -/
structure AddsL (l o : List (Ev V X)) (s s' : St V X) : Prop where
  log : s'.log = s.log ++ l
  own : l.filter (fun e => !e.quiet) = o
  queue : s'.queue = s.queue ++ l.filterMap Ev.task
  le : s.n ≤ s'.n
  num : ∀ t ∈ l.filterMap Ev.task, s.n ≤ t.n ∧ t.n < s'.n
  nodup : ((l.filterMap Ev.task).map (·.n)).Nodup

/-- See `AddsL`. -/
def Adds (o : List (Ev V X)) (s s' : St V X) : Prop := ∃ l, AddsL l o s s'

theorem Adds.refl (s : St V X) : Adds [] s s := ⟨[], by simp, rfl, by simp, Nat.le_refl _, by simp, by simp⟩

theorem Adds.trans {o1 o2 : List (Ev V X)} {s1 s2 s3 : St V X} : Adds o1 s1 s2 → Adds o2 s2 s3 → Adds (o1 ++ o2) s1 s3 := by
  rintro ⟨l1, h1⟩ ⟨l2, h2⟩
  refine ⟨l1 ++ l2, by rw [h2.log, h1.log, List.append_assoc], by rw [List.filter_append, h1.own, h2.own],
    by rw [h2.queue, h1.queue, List.filterMap_append, List.append_assoc], Nat.le_trans h1.le h2.le, fun t ht => ?_, ?_⟩
  · have a1 := h1.le
    have a2 := h2.le
    rw [List.filterMap_append, List.mem_append] at ht
    rcases ht with ht | ht
    · have := h1.num t ht; omega
    · have := h2.num t ht; omega
  · rw [List.filterMap_append, List.map_append, List.nodup_append]
    refine ⟨h1.nodup, h2.nodup, fun a ha b hb e => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hb
    have := h1.num t ht
    have := h2.num t' ht'
    omega

/-- Two quiet operations. -/
theorem Adds.then {s1 s2 s3 : St V X} (h1 : Adds [] s1 s2) (h2 : Adds [] s2 s3) : Adds [] s1 s3 := h1.trans h2

theorem adds_next (s : St V X) : Adds [] s s.next := ⟨[], by simp [St.next], rfl, by simp [St.next], Nat.le_succ _, by simp, by simp⟩

theorem adds_emit (s : St V X) {e : Ev V X} (h : e.quiet = false) : Adds [e] s (s.emit e) :=
  have ht : e.task = none := by cases e <;> simp_all [Ev.quiet, Ev.task]
  ⟨[e], rfl, by simp [h], by simp [St.emit, ht], Nat.le_refl _, by simp [ht], by simp [ht]⟩

theorem adds_quiet (s : St V X) {e : Ev V X} (h : e.quiet = true) (ht : e.task = none) : Adds [] s (s.emit e) :=
  ⟨[e], rfl, by simp [h], by simp [St.emit, ht], Nat.le_refl _, by simp [ht], by simp [ht]⟩

theorem adds_kill (s : St V X) (i : F σ V X) : Adds [] s (s.kill i) := by
  have ht : (i.live.map fun q => (Ev.td q.1 q.2 : Ev V X)).filterMap Ev.task = [] := by
    simp [List.filterMap_eq_nil_iff, Ev.task]
  exact ⟨i.live.map fun q => .td q.1 q.2, rfl, List.filter_eq_nil_iff.2 (by intro e he; obtain ⟨q, _, rfl⟩ := List.mem_map.1 he; simp [Ev.quiet]), by simp [St.kill, ht], Nat.le_refl _, by simp [ht], by simp [ht]⟩

theorem adds_take (s : St V X) (b : Nat) (x : X) (f : PV) : Adds [] s (s.take b x f) :=
  ⟨[.took ⟨s.n, b, x, f⟩], rfl, rfl, rfl, Nat.le_succ _, by simp [Ev.task, St.take], by simp [Ev.task]⟩

theorem adds_run (s : St V X) (v : V) (S : List Nat) : Adds [] s (s.run v S) := (adds_quiet s rfl rfl).then (adds_next _)

theorem adds_undo (s : St V X) (l : Option (V × Nat × V)) : Adds [] s (s.undo l) := by
  rcases l with _ | ⟨_, r, v⟩
  · exact .refl s
  · exact adds_quiet s rfl rfl

/-- Creation adds only quiet events: in particular, no boundary task runs. -/
theorem mk_adds (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X), Adds [] s (mk env t S ev s).1 := by
  intro t
  induction t with
  | nil => intro S ev s; exact .refl s
  | lit t nx ih => intro S ev s; exact (adds_next s).then (ih S ev _)
  | err nx ih =>
    intro S ev s
    cases ev with
    | none => exact ih S none s
    | some a => exact (adds_next s).then (ih S _ _)
  | text f nx ih =>
    intro S ev s
    simp only [mk]
    split
    · exact .refl s
    · exact (adds_next s).then (ih S _ _)
  | eff pre f nx ih =>
    intro S ev s
    simp only [mk]
    split
    · exact ih S ev s
    · split
      · exact .refl s
      · exact (adds_run s _ S).then (ih S _ _)
  | elem tag k nx ihk ih =>
    intro S ev s
    have h1 := (adds_next s).then (ihk S ev s.next)
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1
    · exact h1.then (ih S ev _)
  | ife c k nx ihk ih =>
    intro S ev s
    simp only [mk]
    split
    · exact .refl s
    · exact ih S ev s
    · have h1 := ihk S ev s
      split <;> rename_i he <;> rw [he] at h1
      · exact h1.then (adds_kill _ _)
      · exact h1.then (ih S ev _)
  | bnd p sn k nx _ ihk ih =>
    intro S ev s
    have h1 := (adds_next s).then (ihk (s.n :: S) ev s.next)
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1.then (ih S ev _)
    · split
      · exact (h1.then ((adds_kill _ _).then (adds_take _ _ _ _))).then (ih S ev _)
      · exact h1.then (adds_kill _ _)

theorem guard_adds {env : σ} {p : Props σ X} {b : Nat} {m : Mode X} {s : St V X} {r : Res σ V X} (h : Adds [] s r.1) :
    Adds [] s (guard env p b m r).1 := by
  obtain ⟨s', k, _ | y⟩ := r
  · exact h
  · simp only [guard]
    split
    · exact h.then ((adds_kill _ _).then (adds_take _ _ _ _))
    · exact h

/-- What an action adds: only the action `show` adds an event of a boundary task. -/
theorem act_adds (env : σ) (b : Nat) (p : Props σ X) (sn : Nat → T σ V X) (t : T σ V X) (ev : Option (Args X)) (S : List Nat) (m : Mode X)
    (k : F σ V X) (s : St V X) (a : Act X) :
    ∃ o, Adds o s (doAct env b p sn t ev S m k s a).1 ∧
      match a with
      | .show n c j => match (doAct env b p sn t ev S m k s a).2.2.2 with
        | none => o = [.shown n b c j]
        | some y => o = [.raised n y]
      | _ => o = [] := by
  cases a with
  | raise y => exact ⟨[], .refl s, rfl⟩
  | take y => exact ⟨[], (adds_kill _ _).then (adds_take _ _ _ _), rfl⟩
  | «show» n c j =>
    have h := mk_adds env (sn j) (b :: S) (some c) s
    simp only [doAct]
    split <;> rename_i he <;> rw [he] at h
    · exact ⟨_, h.trans (adds_emit _ rfl), rfl⟩
    · exact ⟨_, (h.then (adds_kill _ _)).trans (adds_emit _ rfl), rfl⟩
  | reset =>
    refine ⟨[], ?_, rfl⟩
    have h := (adds_kill s k).then (mk_adds env t (b :: S) ev _)
    simp only [doAct]
    split <;> rename_i he <;> rw [he] at h
    · exact h
    · split
      · exact h.then ((adds_kill _ _).then (adds_take _ _ _ _))
      · exact h.then ((adds_kill _ _).then (adds_quiet _ rfl rfl))

variable [DecidableEq V]

/-- The traversal of a flush and its user effects add only quiet events: in particular, no boundary task runs. -/
theorem walk_adds (env : σ) (ph : Phase X) (hp : ∀ b, ph.act b = none) : ∀ (i : F σ V X) (S : List Nat) (s : St V X),
    Adds [] s (walk env ph i S s).1 := by
  intro i
  induction i with
  | nil => intro S s; exact .refl s
  | lit _ _ nx ih | err _ _ nx ih => intro S s; exact ih S s
  | text j f d v nx ih =>
    intro S s
    simp only [walk]
    (repeat' split) <;> first | exact .refl s | exact ih S s
  | eff pre f l nx ih =>
    intro S s
    simp only [walk]
    split
    · split
      · exact adds_undo s l
      · exact ((adds_undo s l).then (adds_run _ _ S)).then (ih S _)
    · exact ih S s
  | elem _ _ k nx ihk ih =>
    intro S s
    have h1 := ihk S s
    simp only [walk]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1
    · exact h1.then (ih S _)
  | ife c t ev on k nx ihk ih =>
    intro S s
    have key : ∀ (q : St V X × Bool × F σ V X × Option X), Adds [] s q.1 → ∀ r : Res σ V X,
        (match q with
          | (s', on', k', some y) => (s', .ife c t ev on' k' nx, some y)
          | (s', on', k', none) => ((walk env ph nx S s').1, .ife c t ev on' k' (walk env ph nx S s').2.1, (walk env ph nx S s').2.2)) = r →
        Adds [] s r.1 := by
      rintro ⟨s', on', k', _ | y⟩ h r rfl
      · exact h.then (ih S _)
      · exact h
    simp only [walk]
    refine key _ ?_ _ rfl
    split
    · exact .refl s
    · split
      · exact ihk S s
      · have h1 := (adds_kill s k).then (mk_adds env t S ev _)
        split <;> rename_i he <;> rw [he] at h1
        · exact h1
        · exact h1.then (adds_kill _ _)
    · split
      · exact adds_kill s k
      · exact ihk S s
  | bnd b p sn t ev m k nx ihk ih =>
    intro S s
    have h1 := guard_adds (env := env) (p := p) (b := b) (m := m) (ihk (b :: S) s)
    simp only [walk, hp b]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1
    · exact h1.then (ih S _)

end SvelteAsync.Pkg16SpecialElements12
