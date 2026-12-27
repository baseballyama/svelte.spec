/-
  Annex D.1, package 07-reactivity-13: the hypotheses of the theorems are satisfiable. The states are those that the machine
  computes for one program:

    0 root:  creates 1 and 4                          (the component)
    1 user:  s0; in its first run creates 2           (the creator)
    2 root:  creates 3                                (the root effect in it)
    3 user:  s1; returns a teardown
    4 user:  its first run reads s0, later runs read nothing and return a teardown

  The effects are 0 (template 0), 1 (1), 2 (4), 3 (2) and 4 (3).
-/
import SvelteReactivity.Pkg07Reactivity13

namespace SvelteReactivity.Pkg07Reactivity13.Examples

open SvelteReactivity SvelteReactivity.Pkg07Reactivity13

/-- The program. -/
def g : G Nat Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun t => if t = 0 ∨ t = 2 then .root else .user
  prog := fun t n => match t, n with
    | 0, _ => .spawn 1 (fun _ => .spawn 4 (fun _ => .ret none))
    | 1, 0 => .read (.src 0) (fun _ => .spawn 2 (fun _ => .ret none))
    | 1, _ => .read (.src 0) (fun _ => .ret none)
    | 2, _ => .spawn 3 (fun _ => .ret none)
    | 3, _ => .read (.src 1) (fun _ => .ret (some []))
    | 4, 0 => .read (.src 0) (fun _ => .ret none)
    | _, _ => .ret (some [])
  limit := 10

theorem acyclic : g.x.Acyclic := fun _ => by trivial

/-- The component is mounted and flushed: the root effect 3 exists, created by the run of 1. -/
def st : TS Nat Nat Unit := runs g [(40, .mount 0), (40, .flush)] (TS.init (fun _ => 0))

theorem st_reach : Reach g st := runs_reach (.init _) _

deriving instance DecidableEq for Ev

/-- The record of effect `x` satisfies `p`. -/
def has (st : TS Nat Nat Unit) (x : Nat) (p : Ef Nat Nat → Bool) : Bool := (st.effs x).any p

theorem has_some {st : TS Nat Nat Unit} {x : Nat} {p : Ef Nat Nat → Bool} (h : has st x p = true) : ∃ r, st.effs x = some r ∧ p r = true := by
  unfold has at h
  cases hr : st.effs x with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; exact ⟨r, rfl, h⟩

/-- What follows: the creator runs again, the component is destroyed, and s1 changes. -/
def ops : List (Nat × Op Nat) := [(40, .set 0 1), (40, .flush), (40, .destroy 0), (40, .set 1 1)]

/-- The events of these operations and of a flush: 1 and 2 run again, 0 is destroyed on request with 1 and 2, and 4 runs
  again, after its teardown. -/
def after : List (Ev Nat) :=
  [.start 1, .stop 1 [.src 0], .start 2, .stop 2 [], .ask 0, .destroy 1, .teardown 2, .destroy 2, .destroy 0, .teardown 4, .start 4, .stop 4 [.src 1]]

theorem ev_eq : (step g 40 .flush (runs g ops st)).ev = st.ev ++ after := by decide +kernel

/-- The root effect 3 was created by the run of 1: events 6 to 11 of the mount and the flush. -/
example : (st.ev.drop 5).take 6 = [.start 1, .create 3 2, .start 3, .create 4 3, .stop 3 [], .stop 1 [.src 0]] := by decide +kernel

theorem root3 : ∃ r, st.effs 3 = some r ∧ r.k = .root ∧ r.dead = false := by
  obtain ⟨r, h, hp⟩ := has_some (st := st) (x := 3) (p := fun r => decide (r.k = .root ∧ r.dead = false)) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

/-- 4 is an effect of 3 that read s1. -/
def is4 (r : Ef Nat Nat) : Prop := r.k = .user ∧ r.parent = some 3 ∧ r.dead = false ∧ r.inert = false ∧ r.deps.map (·.sig) = [.src 1]
instance : DecidablePred is4 := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem user4 : ∃ r, st.effs 4 = some r ∧ is4 r := by
  obtain ⟨r, h, hp⟩ := has_some (st := st) (x := 4) (p := fun r => decide (is4 r)) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

theorem rt3 : Rt st.shp 3 := let ⟨_, h, k, _⟩ := root3; ⟨_, shp_some h, k⟩

theorem below4 : Below st.shp 3 4 := by
  obtain ⟨r, h, k1, k2, _⟩ := user4
  exact .sub (shp_some h) (by show r.k ≠ _; rw [k1]; decide) k2 .refl

theorem open4 : Open st.shp 4 := by
  obtain ⟨r, h, k1, k2, k3, k4, _⟩ := user4
  obtain ⟨q, m1, m2, m3⟩ := root3
  exact .sub (shp_some h) k3 (by show r.k ≠ _; rw [k1]; decide) k4 k2 (.root (shp_some m1) m3 m2)

/-- The hypotheses of `root_kept`: the creator of 3 is destroyed, and 3 is not. -/
example : has (runs g (ops ++ [(40, .flush)]) st) 1 (·.dead) = true ∧ ∃ r, (runs g (ops ++ [(40, .flush)]) st).effs 3 = some r ∧ r.dead = false := by
  obtain ⟨r, h, k1, k2⟩ := root3
  obtain ⟨⟨r', h1, h2, _⟩, _⟩ := root_kept st_reach (ops ++ [(40, .flush)]) h k1 k2 (l := after) (by decide +kernel) (by decide)
  exact ⟨by decide +kernel, r', h1, h2⟩

/-- A later request destroys 3 with its effect, which has a teardown: the second case of `root_destroyed_only_if_asked`. -/
example : (runs g (ops ++ [(40, .destroy 3)]) st).ev = (runs g ops st).ev ++ [.ask 3, .teardown 4, .destroy 4, .destroy 3] := by decide +kernel

theorem between {y : Nat} (hy : Below st.shp y 4) : y = 4 ∨ y = 3 := by
  obtain ⟨r, h, _, k2, _⟩ := user4
  obtain ⟨q, m1, m2, _⟩ := root3
  cases hy with
  | refl => exact .inl rfl
  | sub h1 _ h3 h4 =>
    rw [shp_some h] at h1; cases h1
    have e := h3.symm.trans k2; cases e
    cases h4 with
    | refl => exact .inr rfl
    | sub j1 j2 _ _ => rw [shp_some m1] at j1; cases j1; exact absurd m2 j2

/-- The hypotheses of `root_effects_keep_running` hold, after the destruction of the creator of 3; the effect 4 is open and ran
  again. -/
example : Open (step g 40 .flush (runs g ops st)).shp 4 ∧ Ev.start 4 ∈ after := by
  obtain ⟨r, h, k1, _⟩ := user4
  have o := root_effects_keep_running acyclic st_reach rt3 below4 open4 h (by rw [k1]; rfl) ops 40 (by decide +kernel) (l := after) ev_eq
    (fun y _ hy => by rcases between hy with rfl | rfl <;> decide)
  exact ⟨o.1, by decide⟩

/-- The hypotheses of `write_runs`: 4 read s1, which was 0, and s1 becomes 1. -/
example : ∃ l, (step g 40 .flush (step g 40 (.set 1 1) st)).ev = st.ev ++ l ∧ Ev.start 4 ∈ l := by
  obtain ⟨r, h, k1, _, _, _, k5⟩ := user4
  have o := stays_open acyclic st_reach [(40, .set 1 1), (40, .flush)] (by decide +kernel) rt3 below4 open4 (l := [.teardown 4, .start 4, .stop 4 [.src 1]])
    (by decide +kernel) (fun y _ hy => by rcases between hy with rfl | rfl <;> decide)
  obtain ⟨d, hd, hs⟩ := List.mem_map.mp (show Sig.src 1 ∈ r.deps.map (·.sig) by rw [k5]; exact List.mem_singleton.mpr rfl)
  exact write_runs acyclic st_reach h (by rw [k1]; rfl) hd hs (v := 1) (by decide +kernel) 40 40
    (by decide +kernel) o

/-- The state after the run of 2 that reads nothing; its first run read s0. -/
def st2 : TS Nat Nat Unit := runs g [(40, .set 0 1), (40, .flush)] st

theorem st2_reach : Reach g st2 := runs_reach st_reach _

theorem first2 : has st 2 (fun r => decide (r.deps.map (·.sig) = [.src 0])) = true := by decide +kernel

theorem user2 : ∃ r, st2.effs 2 = some r ∧ r.k = .user ∧ r.dead = false ∧ r.ran = true ∧ r.deps = [] := by
  obtain ⟨r, h, hp⟩ := has_some (st := st2) (x := 2) (p := fun r => decide (r.k = .user ∧ r.dead = false ∧ r.ran = true ∧ r.deps = [])) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

/-- The hypotheses of `no_dependencies`: s0 changes again, and 0 is destroyed. -/
example : Ev.start 2 ∉ ([.start 1, .stop 1 [.src 0], .ask 0, .destroy 1, .teardown 2, .destroy 2, .destroy 0] : List (Ev Nat)) := by
  obtain ⟨r, h, k1, k2, k3, k4⟩ := user2
  exact (no_dependencies st2_reach h (by rw [k1]; rfl) k2 k3 k4 [(40, .set 0 2), (40, .flush), (40, .destroy 0)] (by decide +kernel)).1

/-- The hypotheses of `no_dependencies_now`, for the flush after a write of s0. -/
example : Ev.start 2 ∉ ([.start 1, .stop 1 [.src 0]] : List (Ev Nat)) := by
  obtain ⟨r, h, k1, k2, k3, k4⟩ := user2
  have s := wr_step g 0 2 st2
  obtain ⟨r', h1, h2⟩ := (s.k 2).rec' r h
  exact no_dependencies_now (g := g) 40 .fsync (s.wf (reach_wf st2_reach).1) trivial (s.jq (reach_jq st2_reach)) h1
    (by rw [s.stk]; exact stkE_nil (reach_wf st2_reach).2.1 2) (by rw [h2.1, k1]; rfl) (by rw [h2.2.2.2.2.2.1]; exact k2) (by rw [h2.2.2.2.1]; exact k3) (by rw [h2.2.2.1]; exact k4)
    (by decide +kernel)

/-- The hypotheses of `reads_nothing`: the last run of 2 read nothing. -/
example : lastReads 2 st2.ev = some [] := by decide +kernel

/-! A root effect that a derived creates while its owner is paused. (The derived is evaluated for the first time, by another
  derived that IsDirty evaluates: step 2 of sec-executederived keeps the value of one that has run.)

    0 root:   creates 1 and 2
    1 branch: the owner of the derived; it is paused
    2 user:   reads s0; when a flush looks at it, the derived is evaluated and creates 3
    3 root:   creates 4
    4 user:   reads s1

  The effects have the numbers of their templates. -/

/-- The program. -/
def g' : G Nat Nat Unit where
  x := g.x
  kind := fun t => match t with
    | 0 | 3 => .root
    | 1 => .branch
    | _ => .user
  prog := fun t _ => match t with
    | 0 => .spawn 1 (fun _ => .spawn 2 (fun _ => .ret none))
    | 1 => .ret none
    | 2 => .read (.src 0) (fun _ => .ret none)
    | 3 => .spawn 4 (fun _ => .ret none)
    | _ => .read (.src 1) (fun _ => .ret none)
  limit := 10
  evals := fun st => if st.d.sval 0 = 1 ∧ st.next = 3 then [(some 1, 3)] else []

/-- 1 is paused before s0 changes; the next flush evaluates the derived. -/
def st3 : TS Nat Nat Unit := runs g' [(40, .mount 0), (40, .flush), (40, .pause 1), (40, .set 0 1)] (TS.init (fun _ => 0))

theorem st3_reach : Reach g' st3 := runs_reach (.init _) _

def st4 : TS Nat Nat Unit := step g' 40 .flush st3

/-- The parent of the root effect 3 is the paused branch 1. -/
theorem root3' : ∃ r, st4.effs 3 = some r ∧ r.k = .root ∧ r.dead = false ∧ r.parent = some 1 := by
  obtain ⟨r, h, hp⟩ := has_some (st := st4) (x := 3) (p := fun r => decide (r.k = .root ∧ r.dead = false ∧ r.parent = some 1)) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

theorem user4' : ∃ r, st4.effs 4 = some r ∧ r.k = .user ∧ r.dead = false ∧ r.parent = some 3 ∧ r.deps.map (·.sig) = [.src 1] := by
  obtain ⟨r, h, hp⟩ := has_some (st := st4) (x := 4) (p := fun r => decide (r.k = .user ∧ r.dead = false ∧ r.parent = some 3 ∧ r.deps.map (·.sig) = [.src 1])) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

/-- The hypotheses of `root_effects_settle` hold: 1 is inert, and 4 has run. -/
example : has st4 1 (·.inert) = true ∧ ∃ r, st4.effs 4 = some r ∧ r.st = .clean ∧ r.ran = true := by
  obtain ⟨r, h, k1, k2, k3, _⟩ := user4'
  obtain ⟨q, m1, m2, m3, _⟩ := root3'
  have hb : Below st4.shp 3 4 := .sub (shp_some h) (by show r.k ≠ _; rw [k1]; decide) k3 .refl
  have hp : ∀ y, Ev.pause y ∈ st4.ev → y = 1 := by
    have : st4.ev.all (fun e => match e with | .pause y => decide (y = 1) | _ => true) = true := by decide +kernel
    intro y hy; exact of_decide_eq_true (List.all_eq_true.mp this _ hy)
  have o := root_effects_settle (g := g') acyclic st3_reach 40 (by decide +kernel) ⟨_, shp_some m1, m2⟩ hb h (by rw [k1]; rfl) (fun y _ hy => by
    have : y = 4 ∨ y = 3 := by
      cases hy with
      | refl => exact .inl rfl
      | sub h1 _ h3 h4 =>
        rw [show (step g' 40 .flush st3).shp 4 = some r.shp from shp_some h] at h1; cases h1
        have e := h3.symm.trans k3; cases e
        cases h4 with
        | refl => exact .inr rfl
        | sub j1 j2 _ _ => rw [show (step g' 40 .flush st3).shp 3 = some q.shp from shp_some m1] at j1; cases j1; exact absurd m2 j2
    refine ⟨fun hm => ?_, fun s hs => ?_⟩
    · have := hp y hm; omega
    · rcases this with rfl | rfl
      · rw [show (step g' 40 .flush st3).shp 4 = some r.shp from shp_some h] at hs; cases hs; exact k2
      · rw [show (step g' 40 .flush st3).shp 3 = some q.shp from shp_some m1] at hs; cases hs; exact m3)
  exact ⟨by decide +kernel, r, h, o.1, o.2.1⟩

end SvelteReactivity.Pkg07Reactivity13.Examples
