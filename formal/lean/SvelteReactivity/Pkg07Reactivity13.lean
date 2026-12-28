/-
  Annex D.1, package 07-reactivity-13: the theorems.

  * req reactivity.effect.root-independent: `root_kept`, `root_destroyed_only_if_asked`, `stays_open`,
    `root_effects_keep_running`, `keeps_running`, `write_runs`; for effects of a root effect that is created at any time, also
    while its creator is paused: `open_of_unpaused`, `root_effects_settle`;
  * req reactivity.effect.no-dependencies: `no_dependencies`, `reads_nothing`, `no_dependencies_now`.

  They hold for every sequence of operations from outside (`Op`) and every program of effect functions (`P`): the
  function that creates a root effect can be paused, run again or destroyed, by itself, by another effect, during a
  flush, or during a `flushSync()` inside a run.

  Clause references: sec-reactivity-effects, sec-createeffect, sec-destroyeffect, sec-runeffect, sec-updatereaction,
  sec-flushbatch, sec-reactivity-invariants.
-/
import SvelteReactivity.Pkg07Reactivity13Quiet

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps VerStep)
open SvelteReactivity.XSim (VR)

variable {V X R : Type}

section
variable [Inhabited V] [DecidableEq V] {g : G V X R}

/-! ### The states between the operations -/

/-- One operation from outside, before `settle`. -/
theorem opGo_good (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) : Good (fun _ => False) false st (opGo g n o st) := by
  cases o with
  | set i v => exact .step w (wr_step g i v st)
  | assign j v => exact .step w (asg_step g j v st)
  | get s => exact .step w (rd_step g _ s st)
  | flush => exact go_good g n .fsync st w trivial
  | mount t =>
    show Good _ _ st (if g.kind t = .root then _ else _); split
    · exact go_good g n (.spawn none t) st w trivial
    · exact .step w (.refl st)
  | mountAt p t =>
    show Good _ _ st (if st.live p then _ else _); split
    · exact go_good g n (.spawn (some p) t) st w trivial
    · exact .step w (.refl st)
  | destroy e =>
    have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
    have g0 := go_good g n (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
    exact ⟨s.later.trans g0.later, g0.exc, g0.lost, g0.dry, g0.fuel, g0.next, g0.wf, g0.stk, fun x => (g0.fate x).ask⟩
  | pause e => exact .step w (pauseE_step e st)
  | resume e => exact .step w (resumeE_step e st)

/-- The parts of the record that the end of an operation keeps: all but the [[Status]]. -/
def Same0 (r r' : Ef V X) : Prop :=
  r'.k = r.k ∧ r'.t = r.t ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ r'.runs = r.runs ∧ r'.dead = r.dead ∧ r'.td = r.td

/-- The [[Status]] that an exception leaves (step 3.b of sec-flushbatch): `dirty` only for an effect that never ran. -/
theorem leave_status {r : Ef V X} (hb : r.k.br = false) : r.leave.status = if r.ran && decide (r.status = .dirty) then .maybe else r.status := by
  have h : r.leave.k = r.k := rfl
  rw [show r.leave.status = r.leave.left.getD .clean by unfold Ef.status; rw [h, hb]; simp [Ef.leave]]
  unfold Ef.leave; rw [hb]; rfl

/-- `unmark` changes only [[Status]] (`Same0`), and makes no effect `dirty`. -/
theorem unmark_rec {f : Nat → Option (Ef V X)} {x : Nat} {r : Ef V X} (h : f x = some r) :
    ∃ r', unmark f x = some r' ∧ Same0 r r' ∧ (r.k.br = false → r.status ≠ .dirty → r'.status ≠ .dirty) := by
  refine ⟨r.leave, by unfold unmark; rw [h]; rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hb hn => ?_⟩
  rw [leave_status hb]; simp [hn]

/-- The end of an operation keeps the effects (`Same0`: all but the [[Status]], which no effect gets as `dirty`) and the
  events; it counts the operations that an exception ended (`lost`). -/
theorem settle_eq (st : TS V X R) : (∀ x r, st.effs x = some r → ∃ r', (settle st).effs x = some r' ∧ Same0 r r' ∧ (r.k.br = false → r.status ≠ .dirty → r'.status ≠ .dirty)) ∧ (settle st).ev = st.ev ∧ (settle st).d = st.d ∧ (settle st).exc = false ∧ (st.exc = true → (settle st).lost = st.lost + 1) ∧
    (st.exc = false → settle st = { st with count := 0 }) ∧ (st.exc = false → (settle st).lost = st.lost) := by
  unfold settle; split
  · rename_i h; exact ⟨fun _ _ => unmark_rec, rfl, rfl, rfl, fun _ => rfl, fun k => (by rw [h] at k; cases k), fun k => (by rw [h] at k; cases k)⟩
  · rename_i h; exact ⟨fun _ r k => ⟨r, k, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h⟩, rfl, rfl, by simpa using h, fun k => absurd k h, fun _ => rfl, fun _ => rfl⟩

/-- **An exception that ends an operation leaves no mark behind** (sec-flushbatch): every branch and root effect is clean and
  nothing is scheduled, so ResolveRoots does not take an effect that a later write schedules for covered. -/
theorem no_marks_after_exception (n : Nat) (o : Op V) (st : TS V X R) (hx : (opGo g n o st).exc = true) {x : Nat} {r : Ef V X}
    (hr : (step g n o st).effs x = some r) (hb : r.k.br = true) :
    r.status = .clean ∧ (step g n o st).sched = [] ∧ (step g n o st).unproc = [] ∧ (step g n o st).cur = none := by
  have h : step g n o st = settle (opGo g n o st) := rfl
  rw [h] at hr ⊢
  unfold settle at hr ⊢
  rw [ite_eq_left hx] at hr ⊢
  refine ⟨?_, rfl, rfl, rfl⟩
  obtain ⟨r0, _, h2⟩ := unmark_some hr
  rw [status_br hb, h2]; rfl

/-- What holds in every state between operations, also after exceptions. -/
theorem reach_wf {st : TS V X R} (h : Reach g st) : WF st ∧ st.stk = [] ∧ st.exc = false := by
  induction h with
  | init vals => exact ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, rfl, rfl⟩
  | @step st n o _ ih =>
    obtain ⟨w, hs, he⟩ := ih
    have gd := opGo_good (g := g) n o w
    show WF (settle _) ∧ (settle _).stk = [] ∧ (settle _).exc = false
    generalize opGo g n o st = b at gd ⊢
    unfold settle; split
    · refine ⟨⟨fun e r' h => ?_, fun e r' h hd => ?_, fun _ h => (by cases h), fun h => absurd h (Nat.succ_ne_zero _)⟩, rfl, rfl⟩ <;> obtain ⟨r, h1, h2⟩ := unmark_some h
      · exact gd.wf.lt e r h1
      · rw [h2] at hd ⊢; exact gd.wf.td e r h1 hd
    · rename_i hx
      have hx : b.exc = false := by simpa using hx
      refine ⟨wf_q gd.wf rfl rfl rfl, ?_, hx⟩
      have := gd.stk (.inl hx)
      unfold stkE at this; rw [hs] at this
      simpa using this

theorem stkE_nil {st : TS V X R} (h : st.stk = []) (x : Nat) : x ∉ stkE st := by unfold stkE; rw [h]; simp

/-- What happened to `x` between the states `a` and `b` between operations: as `Fate`, where an exception shows in the number of
  operations that an exception ended (`lost`). -/
def Fo (x : Nat) (a b : TS V X R) : Prop :=
  a.lost ≤ b.lost ∧ (∃ l, b.ev = a.ev ++ l) ∧ ∀ l, b.ev = a.ev ++ l → ∀ r, a.effs x = some r →
    (¬ Qt x a ∧ r.k.br = false ∧ (Ev.start x ∈ l ∨ a.lost < b.lost)) ∨
    (∃ r', b.effs x = some r' ∧ (r'.k = r.k ∧ r'.t = r.t ∧ r'.deps = r.deps ∧ r'.ran = r.ran ∧ r'.runs = r.runs) ∧
      (Qt x a → Qt x b) ∧
      ((r'.dead = r.dead ∧ r'.td = r.td ∧ l.filter (about x) = []) ∨
       (r.dead = false ∧ r'.dead = true ∧
         l.filter (about x) = (if r.td.isSome then [Ev.teardown x] else []) ++ [Ev.destroy x] ∧ (r.k = .root → Ev.ask x ∈ l))))

theorem Fo.refl (x : Nat) (a : TS V X R) : Fo x a a := by
  refine ⟨Nat.le_refl _, ⟨[], by simp⟩, fun l hl r hr => .inr ⟨r, hr, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, .inl ⟨rfl, rfl, ?_⟩⟩⟩
  have : l = [] := by simpa using hl
  rw [this]; rfl

theorem Fo.trans {x : Nat} {a b c : TS V X R} (h : Fo x a b) (k : Fo x b c) : Fo x a c := by
  obtain ⟨hb, ⟨l, hl⟩, h⟩ := h
  obtain ⟨kb, ⟨m, hm⟩, k⟩ := k
  refine ⟨Nat.le_trans hb kb, ⟨l ++ m, by rw [hm, hl, List.append_assoc]⟩, fun n hn r hr => ?_⟩
  have : n = l ++ m := List.append_cancel_left (hn.symm.trans (by rw [hm, hl, List.append_assoc]))
  subst this
  rcases h l hl r hr with ⟨h1, h2, h3⟩ | ⟨r', h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2, h3.imp (List.mem_append_left _) (fun h => Nat.lt_of_lt_of_le h kb)⟩
  · rcases k m hm r' h1 with ⟨k1, k2, k3⟩ | ⟨q, k1, k2, k3, k4⟩
    · exact .inl ⟨fun hq => k1 (h3 hq), h2.1 ▸ k2, k3.imp (List.mem_append_right _) (Nat.lt_of_le_of_lt hb)⟩
    · refine .inr ⟨q, k1, ⟨k2.1.trans h2.1, k2.2.1.trans h2.2.1, k2.2.2.1.trans h2.2.2.1, k2.2.2.2.1.trans h2.2.2.2.1, k2.2.2.2.2.trans h2.2.2.2.2⟩, k3 ∘ h3, ?_⟩
      rw [List.filter_append]
      rcases h4 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases k4 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4⟩
      · exact .inl ⟨b1.trans a1, b2.trans a2, by rw [a3, b3]; rfl⟩
      · exact .inr ⟨a1 ▸ b1, b2, by rw [a3, b3, a2]; rfl, fun hk => List.mem_append_right _ (b4 (h2.1.trans hk))⟩
      · exact .inr ⟨a1, b1.trans a2, by rw [a3, b3]; simp, fun hk => List.mem_append_left _ (a4 hk)⟩
      · rw [a2] at b1; cases b1

/-- What happened to an effect during an operation. -/
theorem step_fate {st : TS V X R} (h : Reach g st) (n : Nat) (o : Op V) (x : Nat) : Fo x st (step g n o st) := by
  obtain ⟨w, hs, _⟩ := reach_wf h
  have gd := opGo_good (g := g) n o w
  have hl0 := gd.lost
  obtain ⟨h0, hf⟩ := gd.fate x
  show Fo x st (settle _)
  generalize opGo g n o st = b at h0 hf hl0 ⊢
  obtain ⟨e1, e2, _, _, e5, _, e7⟩ := settle_eq b
  have hle : st.lost ≤ (settle b).lost := by
    cases hx : b.exc with
    | true => rw [e5 hx, hl0]; exact Nat.le_succ _
    | false => rw [e7 hx, hl0]; exact Nat.le_refl _
  refine ⟨hle, by rw [e2]; exact h0.1, fun l hl r hr => ?_⟩
  rw [e2] at hl
  rcases hf l hl (stkE_nil hs x) r hr with ⟨k1, k2, k3⟩ | ⟨_, r', k1, k2, k3, k4⟩
  · refine .inl ⟨k1, k2, k3.imp id (fun k => ?_)⟩
    rw [e5 k, hl0]; exact Nat.lt_succ_self _
  · obtain ⟨r2, a1, ⟨b1, b2, b3, b4, b5, b6, b7⟩, a3⟩ := e1 x r' k1
    refine .inr ⟨r2, a1, ⟨b1.trans k2.1, b2.trans k2.2.1, b3.trans k2.2.2.1, b4.trans k2.2.2.2.1, b5.trans k2.2.2.2.2⟩, fun hq => ?_, by
      rw [b6, b7]; exact k4.imp id (fun ⟨c1, c2, c3, c4⟩ => ⟨c1, c2, c3, fun h => (c4 h).elim id False.elim⟩)⟩
    obtain ⟨⟨q, m1, m2⟩, m3⟩ := k3 hq
    rw [k1] at m1; cases m1
    refine ⟨⟨r2, a1, b3.trans m2.1, a3 m2.2.2 m2.2.1, b1 ▸ m2.2.2⟩, ?_⟩
    unfold NP at *; unfold settle; split
    · simp
    · exact m3

theorem runs_reach {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) : Reach g (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact h
  | cons o ops ih => exact ih (.step o.1 o.2 h)

/-- What happened to an effect during a sequence of operations. -/
theorem runs_fate (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (x : Nat) : Fo x st (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact .refl x st
  | cons o ops ih => exact (step_fate h o.1 o.2 x).trans (ih (.step o.1 o.2 h))

/-! ### Root effects are independent -/

/-- **A root effect is destroyed only if user code asks for it** (req reactivity.effect.root-independent). Let `c` be a root
  effect that is not destroyed, for example one that an effect or the evaluation of a derived created. Whatever operations
  follow, also if its creator runs again, is paused or is destroyed, also if functions throw: if the events `l` since then
  hold no request to destroy `c` (`unmount`, the function that `$effect.root` returned), `c` is not destroyed, its function
  did not run again, its teardown did not run, and `c` still has it. -/
theorem root_kept {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) {c : Nat} {r : Ef V X} (hr : st.effs c = some r) (hk : r.k = .root) (hd : r.dead = false)
    {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l) (ha : Ev.ask c ∉ l) :
    (∃ r', (runs g ops st).effs c = some r' ∧ r'.dead = false ∧ r'.td = r.td ∧ r'.runs = r.runs) ∧
      Ev.start c ∉ l ∧ Ev.teardown c ∉ l ∧ Ev.destroy c ∉ l := by
  rcases (runs_fate ops h c).2.2 l hl r hr with ⟨_, h2, _⟩ | ⟨r', h1, h2, _, h3⟩
  · rw [hk] at h2; cases h2
  · rcases h3 with ⟨a1, a2, a3⟩ | ⟨_, _, _, a4⟩
    · have no : ∀ y, about c y = true → y ∉ l := fun y hy hm => by
        have : y ∈ l.filter (about c) := List.mem_filter.mpr ⟨hm, hy⟩
        rw [a3] at this; cases this
      exact ⟨⟨r', h1, a1.trans hd, a2, h2.2.2.2.2⟩, no _ (by simp [about]), no _ (by simp [about]), no _ (by simp [about])⟩
    · exact (ha (a4 hk)).elim

/-- **The teardown of a root effect runs only when the root effect is destroyed**, and it does run then (req
  reactivity.effect.root-independent): the events of a root effect after its creation are none, or, after a request to
  destroy it, its teardown (if it has one) and its destruction. -/
theorem root_destroyed_only_if_asked {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) {c : Nat} {r : Ef V X} (hr : st.effs c = some r) (hk : r.k = .root)
    {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l) :
    l.filter (about c) = [] ∨ (Ev.ask c ∈ l ∧ l.filter (about c) = (if r.td.isSome then [Ev.teardown c] else []) ++ [Ev.destroy c]) := by
  rcases (runs_fate ops h c).2.2 l hl r hr with ⟨_, h2, _⟩ | ⟨_, _, _, _, h3⟩
  · rw [hk] at h2; cases h2
  · rcases h3 with ⟨_, _, a3⟩ | ⟨_, _, a3, a4⟩
    · exact .inl a3
    · exact .inr ⟨a4 hk, a3⟩

/-! ### Histories without exceptions -/

/-- The states between operations. -/
structure Qs [Keep V X] (g : G V X R) (st : TS V X R) : Prop where
  inv : Inv g.x Non Non Non st
  frames : st.frames = []
  fresh : st.fresh = []
  coll : st.coll = false

theorem init_qs [Keep V X] (vals : Nat → V) : Qs g (TS.init vals : TS V X R) := by
  have hn : ∀ x, (TS.init vals : TS V X R).shp x = none := fun _ => rfl
  refine ⟨⟨⟨fun x => ⟨fun ⟨s, h⟩ => (by rw [hn] at h; cases h), fun h => absurd h (Nat.not_lt_zero _)⟩, fun h => (by rw [hn] at h; cases h), fun h => (by rw [hn] at h; cases h),
      fun h => (by rw [hn] at h; cases h), fun h => (by rw [hn] at h; cases h), fun h => (by rw [hn] at h; cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩,
    ⟨.init vals, fun _ _ h => (by cases h), ⟨fun _ _ h => (by cases h), trivial⟩, fun _ _ h => (by cases h)⟩,
    fun x _ _ ⟨_, h, _⟩ => (by cases h)⟩, rfl, rfl, rfl⟩

variable (hg : g.x.Acyclic)
include hg

theorem opGo_qs [Keep V X] (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (q : Qs g st) (hx : (opGo g n o st).exc = false) :
    Qs g (opGo g n o st) ∧ Lf Non st (opGo g n o st) ∧ (o = .flush → (opGo g n o st).cur = none) := by
  obtain ⟨i, q1, q2, q3⟩ := q
  have ctx : ∀ {b : TS V X R}, Inv g.x Non Non Non b → Ctx Non st b → Qs g b := fun i c =>
    ⟨i, by have := c.fx; unfold Fx at this; rw [q1] at this; exact this, c.fresh.trans q2, c.coll q3⟩
  have up : ∀ {b : TS V X R}, Step st b → UpV g.x Non st b → Qs g b ∧ Lf Non st b := fun s u =>
    ⟨ctx (u.inv i) u.up.ctx, .shp s.later.1 u.up.sh.shp⟩
  cases o with
  | set j v => exact ⟨(up (wr_step g j v st) (wr_up g j v i.vl).1).1, (up (wr_step g j v st) (wr_up g j v i.vl).1).2, fun h => by cases h⟩
  | assign j v => exact ⟨(up (asg_step g j v st) (asg_up g hg j v i.vl).1).1, (up (asg_step g j v st) (asg_up g hg j v i.vl).1).2, fun h => by cases h⟩
  | get s =>
    have u := rd_up (T := Non) g hg false s i.vl (fun h => by cases h)
    exact ⟨(up (rd_step g false s st) u).1, (up (rd_step g false s st) u).2, fun h => by cases h⟩
  | flush =>
    obtain ⟨i1, c1, k⟩ := go_inv g hg n .fsync st w trivial i hx
    exact ⟨ctx i1 c1, go_lf g hg n .fsync st w trivial i hx, fun _ => k⟩
  | mount t =>
    have hx : (if g.kind t = .root then go g n (.spawn none t) st else st).exc = false := hx
    show Qs g (if g.kind t = .root then go g n (.spawn none t) st else st) ∧ Lf Non st (if g.kind t = .root then go g n (.spawn none t) st else st) ∧ _
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      have hp : PreI g (.spawn none t : T V X) st := ⟨i, fun _ h => by cases h⟩
      obtain ⟨i1, c1⟩ := go_inv g hg n (.spawn none t) st w trivial hp hx
      exact ⟨ctx i1 c1, go_lf g hg n (.spawn none t) st w trivial hp hx, fun h => by cases h⟩
    · rename_i hk
      rw [ite_eq_right hk]; exact ⟨⟨i, q1, q2, q3⟩, .refl st, fun h => by cases h⟩
  | mountAt p t =>
    have hx : (if st.live p then go g n (.spawn (some p) t) st else st).exc = false := hx
    show Qs g (if st.live p then go g n (.spawn (some p) t) st else st) ∧ Lf Non st (if st.live p then go g n (.spawn (some p) t) st else st) ∧ _
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      have hp : PreI g (.spawn (some p) t : T V X) st := ⟨i, fun q hq => by cases hq; obtain ⟨r, hr, _⟩ := liveB_iff.mp hk; exact i.vl.lt _ r hr⟩
      obtain ⟨i1, c1⟩ := go_inv g hg n (.spawn (some p) t) st w trivial hp hx
      exact ⟨ctx i1 c1, go_lf g hg n (.spawn (some p) t) st w trivial hp hx, fun h => by cases h⟩
    · rename_i hk
      rw [ite_eq_right hk]; exact ⟨⟨i, q1, q2, q3⟩, .refl st, fun h => by cases h⟩
  | destroy e =>
    have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
    have u : UpV g.x Non st (emit (.ask e) st) := .of' i.vl (emit_up (.ask e) st Non) rfl ⟨rfl, rfl⟩
    obtain ⟨k1, k2, _⟩ := (kill_inv g n).1 e _ Non Non Non Non (s.wf w) (u.inv i) (.inl hx)
    have l1 := (kill_lf g n).1 e _ Non Non Non (s.wf w) (u.inv i) (.inl hx)
    refine ⟨ctx k1 (u.up.ctx.trans k2), ?_, fun h => by cases h⟩
    have l2 := (Lf.shp (P := Non) (b := emit (.ask e) st) ⟨[.ask e], rfl⟩ rfl).trans i.tree.cl l1 (W := (· = e)) (fun _ h => h.elim) (fun _ => id)
    refine l2.absorb (fun x _ l _ _ he hx => .inl ?_)
    obtain ⟨m, hm⟩ := l1.ev
    have he : (go g n (.destroyE e) (emit (.ask e) st)).ev = st.ev ++ l := he
    have : l = .ask e :: m := List.append_cancel_left (he.symm.trans (by rw [hm]; simp [emit]))
    rw [this, show x = e from hx]; simp
  | pause e => obtain ⟨i1, c1⟩ := pause_inv (T := Non) e i; exact ⟨ctx i1 c1, pause_lf e st, fun h => by cases h⟩
  | resume e => obtain ⟨i1, c1⟩ := resume_inv (T := Non) e i; exact ⟨ctx i1 c1, resume_lf e st, fun h => by cases h⟩

/-- An operation that no exception ended. -/
theorem step_calm [Keep V X] (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (q : Qs g st) (hx : (opGo g n o st).exc = false) :
    Qs g (step g n o st) ∧ Lf Non st (step g n o st) ∧ (o = .flush → (step g n o st).cur = none) ∧ step g n o st = { opGo g n o st with count := 0 } := by
  obtain ⟨k1, k2, k3⟩ := opGo_qs hg n o w q hx
  have heq : step g n o st = { opGo g n o st with count := 0 } := (settle_eq (opGo g n o st)).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, heq⟩ <;> rw [heq]
  · have u : UpV g.x Non (opGo g n o st) { opGo g n o st with count := 0 } := .of' k1.inv.vl (by apply up_q <;> rfl) rfl ⟨rfl, rfl⟩
    exact ⟨u.inv k1.inv, k1.frames, k1.fresh, k1.coll⟩
  · exact ⟨k2.ev, k2.ki, k2.de, k2.dd, k2.pa, k2.ih⟩
  · exact k3

omit hg in
/-- An operation that no exception ended counts as calm: `lost` did not grow. -/
theorem step_lost (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) :
    ((opGo g n o st).exc = false ↔ (step g n o st).lost = st.lost) ∧ st.lost ≤ (step g n o st).lost := by
  obtain ⟨_, _, _, _, e5, _, e7⟩ := settle_eq (opGo g n o st)
  have hl := (opGo_good (g := g) n o w).lost
  show (_ ↔ (settle _).lost = _) ∧ _ ≤ (settle _).lost
  cases h : (opGo g n o st).exc with
  | false => rw [e7 h, hl]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, Nat.le_refl _⟩
  | true => rw [e5 h, hl]; exact ⟨⟨fun h => (nomatch h), fun h => absurd h (Nat.succ_ne_self _)⟩, Nat.le_succ _⟩

omit hg in
/-- With no batch, no traversal in progress and no first run in progress, an effect that is neither a branch nor a root effect,
  and neither destroyed nor paused up to its root effect, has no mark (sec-reactivity-invariants). -/
theorem settled [Keep V X] {b : TS V X R} (q : Qs g b) (hstk : b.stk = []) (hcur : b.cur = none) {x : Nat} {r : Ef V X} (hr : b.effs x = some r)
    (hb : r.k.br = false) (ho : Open b.shp x) : r.st = .clean ∧ (r.ran = true ∨ r.status = .dirty) ∧ Seen b.d x r := by
  obtain ⟨i, q1, q2, _⟩ := q
  obtain ⟨u1, u2⟩ := i.bat.u1 hcur
  have noQ : ∀ y, ¬ InQ b y := by
    rintro y (k | ⟨s, k⟩)
    · rw [u1] at k; cases k
    · rw [u2] at k; cases k
  have noD : ∀ y, ¬ Due Non b y := by
    intro y hy
    induction hy with
    | base k =>
      rcases k with k | ⟨q, k, _⟩ | ⟨f, k, _⟩ | ⟨f, k, _⟩ | ⟨_, _, k⟩
      · exact k
      · rw [q2] at k; cases k
      · rw [q1] at k; cases k
      · rw [q1] at k; cases k
      · exact noQ _ k
    | down _ _ _ ih => exact ih
  have hcl : r.st = .clean := by
    refine Classical.byContradiction (fun hn => ?_)
    rcases i.cov x id ho ⟨r, hr, hn⟩ with k | ⟨_, k | ⟨f, k, _⟩⟩
    · exact noD x k
    · exact noQ x k
    · rw [q1] at k; cases k
  obtain ⟨r1, k1, k2, _⟩ := eff_open ho
  rw [hr] at k1; cases k1
  obtain ⟨v1, v2⟩ := i.vl.val x r hr k2 hb (stkE_nil hstk x)
  exact ⟨hcl, v1, (v2 hcl).resolve_left (fun ⟨s, k⟩ => by rw [u2] at k; cases k)⟩

attribute [local instance] Keep.nil

/-- An operation that no exception ended, in a history without exceptions. -/
theorem step_qs (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (q : st.lost = 0 → Qs g st) (hl : (step g n o st).lost = 0) :
    st.lost = 0 ∧ (opGo g n o st).exc = false ∧ Qs g (step g n o st) ∧ Lf Non st (step g n o st) ∧ (o = .flush → (step g n o st).cur = none) ∧
      step g n o st = { opGo g n o st with count := 0 } := by
  obtain ⟨h1, h2⟩ := step_lost (g := g) n o w
  have hl0 : st.lost = 0 := Nat.le_zero.mp (hl ▸ h2)
  have hx := h1.mpr (hl.trans hl0.symm)
  exact ⟨hl0, hx, step_calm hg n o w (q hl0) hx⟩

/-- The invariants hold between operations if no exception ended an operation. -/
theorem reach_qs {st : TS V X R} (h : Reach g st) : st.lost = 0 → Qs g st := by
  induction h with
  | init vals => exact fun _ => init_qs vals
  | step n o h ih => exact fun hl => (step_qs hg n o (reach_wf h).1 ih hl).2.2.1

theorem lost_back {st : TS V X R} (h : Reach g st) (n : Nat) (o : Op V) (hl : (step g n o st).lost = 0) : st.lost = 0 :=
  (step_qs hg n o (reach_wf h).1 (reach_qs hg h) hl).1

theorem runs_lost (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (hl : (runs g ops st).lost = 0) : st.lost = 0 := by
  induction ops generalizing st with
  | nil => exact hl
  | cons o ops ih => exact lost_back hg h o.1 o.2 (ih (.step o.1 o.2 h) hl)

/-- What happened to the life and the pauses of the effects during a sequence of operations. -/
theorem runs_lf (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (hl : (runs g ops st).lost = 0) : Lf Non st (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact .refl st
  | cons o ops ih =>
    have h1 := Reach.step o.1 o.2 h
    have hl1 := runs_lost hg ops h1 hl
    obtain ⟨hl0, _, _, l1, _⟩ := step_qs hg o.1 o.2 (reach_wf h).1 (reach_qs hg h) hl1
    exact l1.trans (reach_qs hg h hl0).inv.tree.cl (ih h1 hl) (fun _ => id) (fun _ => id)

/-! ### The effects of a root effect stay open -/

omit hg in
/-- If both `e` and the root effect `c` are above `x` without a root effect in between, `e` is below `c`. -/
theorem below_linear {σ : Nat → Option Shp} {c x : Nat} (hc : Rt σ c) (h : Below σ c x) : ∀ {e}, Below σ e x → Below σ c e := by
  induction h with
  | refl =>
    intro e he
    cases he with
    | refl => exact .refl
    | sub h1 h2 _ _ => obtain ⟨s, k1, k2⟩ := hc; rw [k1] at h1; cases h1; exact absurd k2 h2
  | sub h1 h2 h3 h4 ih =>
    intro e he
    cases he with
    | refl => exact .sub h1 h2 h3 h4
    | sub k1 _ k3 k4 => rw [h1] at k1; cases k1; rw [h3] at k3; cases k3; exact ih k4

omit hg in
theorem Below.trans {σ : Nat → Option Shp} {a b c : Nat} (h : Below σ a b) (k : Below σ b c) : Below σ a c := by
  induction k with
  | refl => exact h
  | sub h1 h2 h3 _ ih => exact .sub h1 h2 h3 ih

omit hg in
theorem below_le {E : Nat → Prop} {st : TS V X R} (t : Tree E st) {c x : Nat} (h : Below st.shp c x) : c ≤ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | sub h1 _ h3 _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t.par h1 h3))

/-- **What happens to the creator of a root effect does not reach the effects of the root effect** (req
  reactivity.effect.root-independent). Let `x` be an effect of the root effect `c`, with none destroyed or paused between
  them. Whatever operations follow, with their events `l`: if user code does not ask for the destruction of `x`, `c` or an
  effect between them, does not pause one of them, and no effect above `x` up to `c` runs again, then `x` is neither destroyed
  nor paused, nor is any effect up to `c`. The condition does not mention the creator of `c`, nor anything above it. -/
theorem stays_open {st : TS V X R} (h : Reach g st) (ops : List (Nat × Op V)) (hlost : (runs g ops st).lost = 0) {c x : Nat} (hc : Rt st.shp c) (hb : Below st.shp c x)
    (ho : Open st.shp x) {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) : Open (runs g ops st).shp x := by
  have lf := runs_lf hg ops h hlost
  have hdes : ∀ y s, st.shp y = some s → (∃ s', (runs g ops st).shp y = some s' ∧ s'.dead = false) → Ev.start y ∉ l → Ev.destroy y ∉ l := by
    rintro y s hs ⟨s', h1, h2⟩ hns
    obtain ⟨r, hr, _⟩ := shp_inv hs
    obtain ⟨r', hr', rfl⟩ := shp_inv h1
    rcases (runs_fate ops h y).2.2 l hl r hr with ⟨_, _, k | k⟩ | ⟨q, k1, _, _, ⟨_, _, k3⟩ | ⟨_, k2, _⟩⟩
    · exact absurd k hns
    · rw [hlost] at k; exact absurd k (Nat.not_lt_zero _)
    · intro hm
      have : Ev.destroy y ∈ l.filter (about y) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
      rw [k3] at this; cases this
    · rw [hr'] at k1; cases k1; have h2 : r'.dead = false := h2; rw [k2] at h2; cases h2
  -- from the root effect down to `x`
  have key : ∀ y, Below st.shp c y → Below st.shp y x → Open st.shp y → Open (runs g ops st).shp y := by
    intro y hy
    induction hy with
    | refl =>
      intro hcx o
      obtain ⟨s, k1, k2⟩ := hc
      obtain ⟨r, hr, rfl⟩ := shp_inv k1
      obtain ⟨s2, m1, m2⟩ := o.live
      rw [k1] at m1; cases m1
      obtain ⟨⟨r', n1, n2, _⟩, _⟩ := root_kept h ops hr k2 m2 hl (hq c .refl hcx).1
      obtain ⟨s', n3, n4, _⟩ := lf.ki c _ k1
      rw [shp_some n1] at n3; cases n3
      exact .root (shp_some n1) n2 (n4.trans k2)
    | @sub y p s h1 h2 h3 h4 ih =>
      intro hyx o
      have hcy : Below st.shp c y := .sub h1 h2 h3 h4
      have tr := (reach_qs hg h (runs_lost hg ops h hlost)).inv.tree
      have hpx : Below st.shp p x := (Below.sub h1 h2 h3 .refl).trans hyx
      have op := ih hpx (o.up h1 h2 h3)
      have hne : p ≠ x := by have := tr.par h1 h3; have := below_le tr hyx; omega
      have hsp : Ev.start p ∉ l := (hq p h4 hpx).2.2 hne
      obtain ⟨s1, m1, m2⟩ := o.live
      rw [h1] at m1; cases m1
      have hi : s.inert = false := by
        cases o with
        | root k1 _ k3 => rw [h1] at k1; cases k1; exact absurd k3 h2
        | sub k1 _ _ k4 _ _ => rw [h1] at k1; cases k1; exact k4
      obtain ⟨s', n1, n2, n3⟩ := lf.ki y s h1
      have hd' : s'.dead = false := by
        cases hd : s'.dead with
        | false => rfl
        | true =>
          exfalso
          rcases lf.dd y s s' l h1 n1 hl h2 m2 hd with k | ⟨p', k1, k2⟩ | k
          · exact (hq y hcy hyx).1 k
          · rw [h3] at k1; cases k1
            obtain ⟨q, hq'⟩ := tr.cl y s p h1 h2 h3
            exact k2.elim hsp (hdes p q hq' op.live hsp)
          · exact k
      have hi' : s'.inert = false := by
        cases hd : s'.inert with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨e, k1, k2⟩ := lf.pa y s s' l h1 n1 hl h2 hi hd
          exact (hq e (below_linear hc hcy k2) (k2.trans hyx)).2.1 k1
      exact .sub n1 hd' (by rw [n2]; exact h2) hi' ((n3 h2).trans h3) op
  exact key x hb .refl ho

/-! ### They keep running -/

/-- After a flush that no exception ended, nothing is scheduled and no traversal is in progress, so an effect that is neither
  destroyed nor paused up to its root effect is clean: it ran, and its dependencies are up to date (sec-reactivity-invariants). -/
theorem flush_settles {st : TS V X R} (h : Reach g st) (n : Nat) (hlost : (step g n .flush st).lost = 0) {x : Nat} {r : Ef V X} (hr : (step g n .flush st).effs x = some r)
    (hb : r.k.br = false) (ho : Open (step g n .flush st).shp x) : r.st = .clean ∧ r.ran = true ∧ CleanDeps (step g n .flush st).d r.deps := by
  obtain ⟨_, _, q, _, hcur, _⟩ := step_qs hg n .flush (reach_wf h).1 (reach_qs hg h) hlost
  have hlf := (reach_wf (.step n .flush h)).1.lf hlost x r hr
  obtain ⟨hcl, v1, v2⟩ := settled q (reach_wf (.step n .flush h)).2.1 (hcur rfl) hr hb ho
  refine ⟨hcl, v1.resolve_right (by unfold Ef.status; rw [hcl, hlf]; simp), ?_⟩
  rcases v2 with k | ⟨k, _⟩ | k
  · exact k
  · rw [hlf] at k; cases k
  · exact k.elim

/-- In every state between operations a recorded version stands for the recorded value. -/
theorem reach_vi {st : TS V X R} (h : Reach g st) : Vi g st := by
  induction h with
  | init vals => exact ⟨.init vals, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | step n o _ ih => exact (step_vs' hg n o _ ih).1

theorem runs_vs (ops : List (Nat × Op V)) (st : TS V X R) : Vs g st (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact vs_refl hg st
  | cons o ops ih => exact (step_vs' hg o.1 o.2 st).trans (ih _)

/-- **An effect that is open after a flush did not miss a change** (req reactivity.effect.root-independent). Let `x` be an
  effect that is neither a branch nor a root effect, `rx` its record. After any operations `ops` and a flush, with no
  exception that ended an operation, if `x` is neither destroyed nor paused up to its root effect, then a run of `x` has
  started since, or every signal that the last run of `x` read has the version and the value that this run saw, before
  and after the flush. -/
theorem keeps_running {st : TS V X R} (h : Reach g st) {x : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false) (ops : List (Nat × Op V)) (n : Nat)
    (hlost : (step g n .flush (runs g ops st)).lost = 0) (ho : Open (step g n .flush (runs g ops st)).shp x) :
    ∃ l, (step g n .flush (runs g ops st)).ev = st.ev ++ l ∧ (Ev.start x ∈ l ∨
      ∀ d ∈ rx.deps, (runs g ops st).d.curVer d.sig = d.ver ∧ (step g n .flush (runs g ops st)).d.curVer d.sig = d.ver ∧ (step g n .flush (runs g ops st)).d.cur d.sig = d.val) := by
  have hs := runs_reach h ops
  have hf := (runs_fate ops h x).trans (step_fate hs n .flush x)
  obtain ⟨_, ⟨l, hl⟩, hf⟩ := hf
  refine ⟨l, hl, ?_⟩
  rcases hf l hl rx hr with ⟨_, _, k⟩ | ⟨r', k1, k2, _, _⟩
  · refine .inl (k.resolve_right (fun k => ?_))
    rw [hlost] at k; exact absurd k (Nat.not_lt_zero _)
  · refine .inr (fun d hd => ?_)
    have hc := (flush_settles hg hs n hlost k1 (by rw [k2.1]; exact hb) ho).2.2
    rw [k2.2.2.1] at hc
    have c1 := (hc d hd).1
    have v0 := reach_vi hg h
    have v1 := (runs_vs hg ops st v0)
    have v2 := (step_vs' hg n .flush (runs g ops st) v1.1)
    have hle := (v0.2.1 x rx hr d hd).1
    refine ⟨?_, c1, ((v2.1.2.1 x r' k1) d (by rw [k2.2.2.1]; exact hd)).2 c1⟩
    by_cases hv : (step g n .flush (runs g ops st)).d.curVer d.sig = (runs g ops st).d.curVer d.sig
    · exact hv.symm.trans c1
    · have h1 := v2.2.verFresh d.sig hv
      have h2 := v1.2.wv
      omega

/-- **The effects of a root effect keep running, whatever happens to the creator of the root effect** (req
  reactivity.effect.root-independent): `stays_open` and `keeps_running` together. `c` is a root effect and `x` an effect of
  it that is open; the events `l` of the operations `ops` and of a flush hold no request to destroy or to pause an effect
  from `c` to `x` and no new run of an effect between them. Then `x` is still open, and it ran again or has seen the
  present values of everything that it read. -/
theorem root_effects_keep_running {st : TS V X R} (h : Reach g st) {c x : Nat} (hc : Rt st.shp c) (hbl : Below st.shp c x) (ho : Open st.shp x) {rx : Ef V X} (hr : st.effs x = some rx)
    (hb : rx.k.br = false) (ops : List (Nat × Op V)) (n : Nat) (hlost : (step g n .flush (runs g ops st)).lost = 0) {l : List (Ev V)}
    (hl : (step g n .flush (runs g ops st)).ev = st.ev ++ l)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.ask y ∉ l ∧ Ev.pause y ∉ l ∧ (y ≠ x → Ev.start y ∉ l)) :
    Open (step g n .flush (runs g ops st)).shp x ∧ (Ev.start x ∈ l ∨
      ∀ d ∈ rx.deps, (runs g ops st).d.curVer d.sig = d.ver ∧ (step g n .flush (runs g ops st)).d.cur d.sig = d.val) := by
  have happ : runs g (ops ++ [(n, .flush)]) st = step g n .flush (runs g ops st) := by unfold runs; rw [List.foldl_append]; rfl
  have o := stays_open hg h (ops ++ [(n, .flush)]) (by rw [happ]; exact hlost) hc hbl ho (by rw [happ]; exact hl) hq
  rw [happ] at o
  obtain ⟨m, h1, h2⟩ := keeps_running hg h hr hb ops n hlost o
  have : m = l := List.append_cancel_left (h1.symm.trans hl)
  subst this
  exact ⟨o, h2.imp id (fun k d hd => ⟨(k d hd).1, (k d hd).2.2⟩)⟩

/-- In a state between operations, an effect is inert only if an effect between it and its nearest root effect has been paused. -/
theorem reach_ih {st : TS V X R} (h : Reach g st) : st.lost = 0 → Ih st := by
  induction h with
  | init vals => exact fun _ x s hs => by cases hs
  | step n o h ih =>
    intro hl
    obtain ⟨h0, _, _, l, _⟩ := step_qs hg n o (reach_wf h).1 (reach_qs hg h) hl
    exact l.ih (ih h0)

/-- **The pause of its creator does not pause a root effect, whenever it is created** (req
  reactivity.effect.root-independent). In a history without exceptions, let `x` be an effect of the root effect `c`. If no
  effect from `c` to `x` is destroyed, and none has ever been paused, `x` is open. In particular the effects of a root effect
  that was created in a paused branch are not paused. -/
theorem open_of_unpaused {st : TS V X R} (h : Reach g st) (hlost : st.lost = 0) {c x : Nat} (hc : Rt st.shp c) (hb : Below st.shp c x)
    (hq : ∀ y, Below st.shp c y → Below st.shp y x → Ev.pause y ∉ st.ev ∧ ∀ s, st.shp y = some s → s.dead = false) : Open st.shp x := by
  have key : ∀ y, Below st.shp c y → Below st.shp y x → Open st.shp y := by
    intro y hy
    induction hy with
    | refl => intro hx; obtain ⟨s, k1, k2⟩ := hc; exact .root k1 ((hq c .refl hx).2 s k1) k2
    | @sub y p s h1 h2 h3 h4 ih =>
      intro hyx
      have hcy : Below st.shp c y := .sub h1 h2 h3 h4
      refine .sub h1 ((hq y hcy hyx).2 s h1) h2 ?_ h3 (ih ((Below.sub h1 h2 h3 .refl).trans hyx))
      cases hi : s.inert with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, e, k1, k2⟩ := reach_ih hg h hlost y s h1 hi
        exact (hq e (below_linear hc hcy k2) (k2.trans hyx)).1 k1
  exact key x hb .refl

/-- **Every effect of a root effect keeps running** (req reactivity.effect.root-independent). After any flush of a history
  without exceptions, let `c` be a root effect and `x` an effect of it, neither a branch nor a root effect; no effect from `c`
  to `x` is destroyed, and none has ever been paused. Then `x` has run, no change of a signal that its last run read is
  waiting for it, and that run read the present values. Nothing is assumed of the creator of `c`, nor of the time at which
  `c` was created: it can be destroyed or paused, also when it created `c`, and `c` can come from the evaluation of a derived
  by a run (`spawnAt`), by IsDirty during the flush (`evals`), or from outside (`mountAt`). -/
theorem root_effects_settle {st : TS V X R} (h : Reach g st) (n : Nat) (hlost : (step g n .flush st).lost = 0) {c x : Nat} {r : Ef V X}
    (hc : Rt (step g n .flush st).shp c) (hb : Below (step g n .flush st).shp c x) (hr : (step g n .flush st).effs x = some r) (hk : r.k.br = false)
    (hq : ∀ y, Below (step g n .flush st).shp c y → Below (step g n .flush st).shp y x →
      Ev.pause y ∉ (step g n .flush st).ev ∧ ∀ s, (step g n .flush st).shp y = some s → s.dead = false) :
    r.st = .clean ∧ r.ran = true ∧ ∀ d ∈ r.deps, (step g n .flush st).d.curVer d.sig = d.ver ∧ (step g n .flush st).d.cur d.sig = d.val := by
  have o := open_of_unpaused hg (.step n .flush h) hlost hc hb hq
  obtain ⟨h1, h2, h3⟩ := flush_settles hg h n hlost hr hk o
  refine ⟨h1, h2, fun d hd => ?_⟩
  have v := (reach_vi hg (.step n .flush h)).2.1 x r hr d hd
  exact ⟨(h3 d hd).1, v.2 (h3 d hd).1⟩

/-- A write that changes a source which the last run of `x` read runs `x` in the next flush, if `x` is open after it (req
  reactivity.effect.root-independent). -/
theorem write_runs {st : TS V X R} (h : Reach g st) {x i : Nat} {rx : Ef V X} (hr : st.effs x = some rx) (hb : rx.k.br = false) {d : Dep (Except X V)} (hm : d ∈ rx.deps) (hi : d.sig = .src i)
    {v : V} (hne : g.x.srcEquals i v (st.d.sval i) = false) (n m : Nat) (hlost : (step g n .flush (step g m (.set i v) st)).lost = 0)
    (ho : Open (step g n .flush (step g m (.set i v) st)).shp x) : ∃ l, (step g n .flush (step g m (.set i v) st)).ev = st.ev ++ l ∧ Ev.start x ∈ l := by
  obtain ⟨l, h1, h2⟩ := keeps_running hg h hr hb [(m, .set i v)] n hlost ho
  refine ⟨l, h1, h2.resolve_right (fun k => ?_)⟩
  have hv := (k d hm).1
  have hle := ((reach_vi hg h).2.1 x rx hr d hm).1
  have hd : (runs g [(m, .set i v)] st).d = XM.setS g.x i v st.d := by
    show (settle (wr g i v st)).d = _
    rw [(settle_eq _).2.2.1]
    unfold wr; rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [addW_d]; exact (markAll_dk _ _).1
  rw [hd, hi] at hv
  have : (XM.setS g.x i v st.d).sver i = st.d.wv + 1 := by unfold XM.setS; rw [hne]; simp [fset]
  have hv : (XM.setS g.x i v st.d).sver i = d.ver := hv
  omega

/-! ### Effects without dependencies -/

omit hg in
/-- `Jq` holds in every state between operations, also after exceptions. -/
theorem reach_jq {st : TS V X R} (h : Reach g st) : Jq st := by
  induction h with
  | init vals => exact fun _ => ⟨fun _ h => (nomatch h), fun _ => ⟨rfl, by simp [stkE, TS.init], by simp [TS.init]⟩⟩
  | @step st n o h j =>
    obtain ⟨w, hs, _⟩ := reach_wf h
    have this : Jq (opGo g n o st) := by
      cases o with
      | set i v => exact (wr_step g i v st).jq j
      | assign k v => exact (asg_step g k v st).jq j
      | get s => exact (rd_step g _ s st).jq j
      | flush => exact go_jq g n .fsync st w trivial j
      | mount t =>
        show Jq (if g.kind t = .root then _ else _); split
        · exact go_jq g n (.spawn none t) st w trivial j
        · exact j
      | mountAt p t =>
        show Jq (if st.live p then _ else _); split
        · exact go_jq g n (.spawn (some p) t) st w trivial j
        · exact j
      | destroy e =>
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        exact go_jq g n (.destroyE e) _ (s.wf w) trivial (s.jq j)
      | pause e => exact (pauseE_step e st).jq j
      | resume e => exact (resumeE_step e st).jq j
    show Jq (settle _)
    generalize opGo g n o st = b at this ⊢
    unfold settle; split
    · refine fun x => ⟨fun r' hr' hd' => ?_, fun hn => ⟨((this x).2 ?_).1, by simp [stkE], ((this x).2 ?_).2.2⟩⟩
      · obtain ⟨r, hr, _⟩ := unmark_some hr'
        obtain ⟨r2, a1, ⟨b1, _, b3, b4, _, b6, _⟩, a3⟩ := unmark_rec hr
        have : r2 = r' := Option.some.inj (a1.symm.trans hr')
        subst this
        obtain ⟨j1, j2, _, j4⟩ := (this x).1 r hr (b6.symm.trans hd')
        refine ⟨fun h1 h2 h3 => ⟨?_, by simp [NP]⟩, by rw [b3, b4]; exact j2, fun h => by simp [stkE] at h, j4⟩
        have hb : r.k.br = false := by rw [← b1]; exact h1
        obtain ⟨⟨q, m1, m2⟩, _⟩ := j1 hb (b4.symm.trans h2) (b3.symm.trans h3)
        rw [hr] at m1; cases m1
        exact ⟨r2, a1, h3, a3 hb m2.2.1, h1⟩
      all_goals cases hb : b.effs x with
        | none => rfl
        | some r => obtain ⟨r2, a1, _⟩ := unmark_rec hb; rw [show unmark b.effs x = none from hn] at a1; cases a1
    · exact (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl) : Step b { b with count := 0 }).jq this

omit hg in
/-- **An effect whose last run read no signal never runs again** (req reactivity.effect.no-dependencies). Let the last run of
  `x` that ended have read nothing (`ran`, and [[Deps]] is empty: sec-commitdependencies), also if an earlier run read
  signals and one of them changed during the last run, and also if that run threw: `st` is any state between operations, also
  of a history with exceptions. Whatever operations follow, no run of `x` starts; its events in `l` are none, or, when it is
  destroyed, its teardown (if it has one) and its destruction. -/
theorem no_dependencies {st : TS V X R} (h : Reach g st) {x : Nat} {r : Ef V X} (hr : st.effs x = some r) (hb : r.k.br = false) (hd : r.dead = false)
    (hn : r.ran = true) (hdeps : r.deps = []) (ops : List (Nat × Op V)) {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l) :
    Ev.start x ∉ l ∧ ∃ r', (runs g ops st).effs x = some r' ∧ r'.runs = r.runs ∧
      ((r'.dead = false ∧ r'.td = r.td ∧ l.filter (about x) = []) ∨
        (r'.dead = true ∧ l.filter (about x) = (if r.td.isSome then [Ev.teardown x] else []) ++ [Ev.destroy x])) := by
  have hq := ((reach_jq h x).1 r hr hd).1 hb hn hdeps
  rcases (runs_fate ops h x).2.2 l hl r hr with ⟨k, _⟩ | ⟨r', h1, h2, _, h3⟩
  · exact absurd hq k
  · have no : ∀ L : List (Ev V), l.filter (about x) = L → Ev.start x ∉ L → Ev.start x ∉ l := fun L h1 h2 hm => h2 (h1 ▸ List.mem_filter.mpr ⟨hm, by simp [about]⟩)
    rcases h3 with ⟨a1, a2, a3⟩ | ⟨_, a2, a3, _⟩
    · exact ⟨no _ a3 (by simp), r', h1, h2.2.2.2.2, .inl ⟨a1.trans hd, a2, a3⟩⟩
    · exact ⟨no _ a3 (by split <;> simp), r', h1, h2.2.2.2.2, .inr ⟨a2, a3⟩⟩

omit hg in
/-- **The same in terms of what happened** (req reactivity.effect.no-dependencies): the last run of `x` that ended read no
  signal outside `untrack` (`lastReads`, from the event `stop`). Then no run of `x` starts any more, and its teardown, if it has
  one, is called when it is destroyed and not before. -/
theorem reads_nothing {st : TS V X R} (h : Reach g st) {x : Nat} (hrd : lastReads x st.ev = some []) {r : Ef V X} (hr : st.effs x = some r) (hb : r.k.br = false)
    (hd : r.dead = false) (ops : List (Nat × Op V)) {l : List (Ev V)} (hl : (runs g ops st).ev = st.ev ++ l) :
    Ev.start x ∉ l ∧ (l.filter (about x) = [] ∨ l.filter (about x) = (if r.td.isSome then [Ev.teardown x] else []) ++ [Ev.destroy x]) := by
  have k := ((reach_jq h x).1 r hr hd).2.1
  rw [hrd] at k
  have hn : r.ran = true := by
    cases hn : r.ran with
    | true => rfl
    | false => rw [hn] at k; cases k
  rw [hn] at k
  have hdeps : r.deps = [] := by simpa using k.symm
  obtain ⟨h1, _, _, _, h2⟩ := no_dependencies h hr hb hd hn hdeps ops hl
  exact ⟨h1, h2.imp (·.2.2) (·.2)⟩

omit hg in
/-- **In the same operation, too** (req reactivity.effect.no-dependencies): after any task `t` (the rest of a function, a flush, a
  traversal) that starts while no run of `x` is in progress and the last run of `x` read nothing, no run of `x` has
  started: it does not run again in the flush in which it ran. `Jq st` holds in every state that a task reaches
  (`go_jq`), and the end of a run establishes it (`commit_jq`, and `abrupt_jq` for a run that throws). -/
theorem no_dependencies_now (n : Nat) (t : T V X) {st : TS V X R} (w : WF st) (hp : Pre t st) (j : Jq st) {x : Nat} {r : Ef V X} (hr : st.effs x = some r) (hs : x ∉ stkE st) (hb : r.k.br = false)
    (hd : r.dead = false) (hn : r.ran = true) (hdeps : r.deps = []) {l : List (Ev V)} (hl : (go g n t st).ev = st.ev ++ l) : Ev.start x ∉ l := by
  have hq := ((j x).1 r hr hd).1 hb hn hdeps
  rcases ((go_good g n t st w hp).fate x).2 l hl hs r hr with ⟨k, _⟩ | ⟨_, r', h1, h2, _, h3⟩
  · exact absurd hq k
  · intro hm
    have hm : Ev.start x ∈ l.filter (about x) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
    rcases h3 with ⟨_, _, a3⟩ | ⟨_, _, a3, _⟩ <;> rw [a3] at hm
    · cases hm
    · revert hm; split <;> simp

end

end SvelteReactivity.Pkg07Reactivity13
