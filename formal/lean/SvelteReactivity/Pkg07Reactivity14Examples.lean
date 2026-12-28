/-
  Annex D.1, package 07-reactivity-14: the hypotheses of the theorems are satisfiable, in a state that an exception left. The
  states are those that the machine computes for one program:

    0 root:  creates 1 and 2                          (the component)
    1 pre:   reads s0; if it is 1, writes 1 to s1 and throws
    2 user:  creates 3                                (the creator)
    3 root:  creates 4                                (the root effect in it)
    4 user:  reads s1 and s2, and returns a teardown

  The effects have the numbers of their templates. The write of 1 marks 4 in the traversal of the flush that the exception ends.
-/
import SvelteReactivity.Pkg07Reactivity14
import SvelteReactivity.Pkg07Reactivity13Examples

namespace SvelteReactivity.Pkg07Reactivity14.Examples

open SvelteReactivity SvelteReactivity.Pkg07Reactivity13 SvelteReactivity.Pkg07Reactivity14
open SvelteReactivity.Pkg07Reactivity13.Examples (has has_some)

/-- The program. -/
def g : G Nat Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun t => if t = 0 ∨ t = 3 then .root else if t = 1 then .sync else .user
  prog := fun t _ => match t with
    | 0 => .spawn 1 (fun _ => .spawn 2 (fun _ => .ret none))
    | 1 => .read (.src 0) (fun v => match v with
      | .ok 1 => .write 1 1 .throw
      | _ => .ret none)
    | 2 => .spawn 3 (fun _ => .ret none)
    | 3 => .spawn 4 (fun _ => .ret none)
    | _ => .read (.src 1) (fun _ => .read (.src 2) (fun _ => .ret (some [])))
  limit := 10

theorem acyclic : g.x.Acyclic := fun _ => by trivial

/-- The component is mounted and flushed; the next flush ends with the exception of 1. -/
def st : TS Nat Nat Unit := runs g [(40, .mount 0), (40, .flush), (40, .set 0 1), (40, .flush)] (TS.init (fun _ => 0))

theorem st_reach : Reach g st := runs_reach (.init _) _

/-- An exception ended one operation, and the machine did not run out of fuel. -/
example : st.lost = 1 ∧ st.dry = false := by decide +kernel

/-- 3 was created by the run of 2, and 4 did not run after s1 changed: the flush left it behind. -/
example : st.ev = [.create 0 0, .start 0, .create 1 1, .start 1, .stop 1 [.src 0], .create 2 2, .stop 0 [], .start 2, .create 3 3, .start 3, .create 4 4, .stop 3 [], .stop 2 [],
      .start 4, .stop 4 [.src 1, .src 2], .start 1, .stop 1 [.src 0]] ∧
    has st 4 (fun r => decide (r.left = some .maybe)) = true ∧ st.d.sval 1 = 1 := by decide +kernel

theorem root3 : ∃ r, st.effs 3 = some r ∧ r.k = .root ∧ r.dead = false := by
  obtain ⟨r, h, hp⟩ := has_some (st := st) (x := 3) (p := fun r => decide (r.k = .root ∧ r.dead = false)) (by decide +kernel)
  exact ⟨r, h, of_decide_eq_true hp⟩

/-- 4 is an effect of 3 that read s1 and s2. -/
def is4 (r : Ef Nat Nat) : Prop := r.k = .user ∧ r.parent = some 3 ∧ r.dead = false ∧ r.inert = false ∧ r.deps.map (·.sig) = [.src 1, .src 2]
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

/-- The hypotheses of `root_effects_see_changes` (so also those of `stays_open`, `change_runs` and `write_runs`): after the
  exception s1 changes, and the component is destroyed with the creator of 3. 4 is open and runs again. -/
example : Open (step g 40 .flush (runs g [(40, .destroy 0)] (step g 40 (.set 1 5) st))).shp 4 ∧
    Ev.start 4 ∈ ([.ask 0, .destroy 1, .destroy 2, .destroy 0, .teardown 4, .start 4, .stop 4 [.src 1, .src 2]] : List (Ev Nat)) := by
  obtain ⟨r, h, k1, _, _, _, k5⟩ := user4
  obtain ⟨d, hd, hs⟩ := List.mem_map.mp (show Sig.src 1 ∈ r.deps.map (·.sig) by rw [k5]; exact List.mem_cons_self)
  exact root_effects_see_changes acyclic st_reach rt3 below4 open4 h (by rw [k1]; rfl) (m := 40) (o := .set 1 5) (s := .src 1)
    ⟨rfl, by decide +kernel⟩ ⟨d, hd, hs⟩ [(40, .destroy 0)] 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun y _ hy => by rcases between hy with rfl | rfl <;> decide)

/-- The hypotheses of `root_effects_keep_running` (and of `keeps_running`), for the signal s2, which is up to date in the state that
  the exception left. -/
example : ∃ r, st.effs 4 = some r ∧ (∃ d ∈ r.deps, d.sig = .src 2 ∧ SvelteReactivity.XM.CleanDeps st.d [d]) ∧
    ∃ l, (step g 40 .flush (runs g [(40, .set 2 7)] st)).ev = st.ev ++ l ∧ Ev.start 4 ∈ l := by
  obtain ⟨r, h, k1, _, _, _, k5⟩ := user4
  obtain ⟨d, hd, hs⟩ := List.mem_map.mp (show Sig.src 2 ∈ r.deps.map (·.sig) by rw [k5]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hv : r.deps.all (fun d => decide (d.sig = .src 2 → d.ver = st.d.sver 2)) = true := by
    have e : has st 4 (fun r => r.deps.all (fun d => decide (d.sig = .src 2 → d.ver = st.d.sver 2))) = true := by decide +kernel
    unfold has at e; rw [h] at e; exact e
  have hc : SvelteReactivity.XM.CleanDeps st.d [d] := by
    intro dp hm
    rw [List.mem_singleton.mp hm, hs]
    exact ⟨((of_decide_eq_true (List.all_eq_true.mp hv d hd)) hs).symm, by rw [SvelteReactivity.XM.fresh]; trivial⟩
  refine ⟨r, h, ⟨d, hd, hs, hc⟩, [.teardown 4, .start 4, .stop 4 [.src 1, .src 2]], by decide +kernel, by decide⟩

/-- The hypotheses of `root_effects_keep_teardown` (and of `left_alone`): the component and with it the creator of 3 are destroyed
  after the exception. 4 does not run again, and it keeps its teardown, which is not called. -/
example : Ev.teardown 4 ∉ ([.ask 0, .destroy 1, .destroy 2, .destroy 0] : List (Ev Nat)) ∧
    ∃ r, (runs g [(40, .destroy 0), (40, .flush)] st).effs 4 = some r ∧ r.dead = false ∧ r.td = some [] := by
  obtain ⟨r, h, _⟩ := user4
  have ht : r.td = some [] := by
    have e : has st 4 (fun r => decide (r.td = some [])) = true := by decide +kernel
    unfold has at e; rw [h] at e; exact of_decide_eq_true e
  have k := (root_effects_keep_teardown acyclic st_reach [(40, .destroy 0), (40, .flush)] (by decide +kernel) rt3 below4 open4 h
    (l := [.ask 0, .destroy 1, .destroy 2, .destroy 0]) (by decide +kernel) (fun y _ hy => by rcases between hy with rfl | rfl <;> decide)).2
  obtain ⟨k1, r', k2, k3, k4⟩ := k.resolve_left (by decide)
  exact ⟨k1, r', k2, k3, k4.trans ht⟩

/-- The second case of `root_effects_settle`: a flush with nothing to do does not run 4, which the exception left behind. -/
example : (step g 40 .flush st).ev = st.ev ∧ (step g 40 .flush st).lost = st.lost ∧ (step g 40 .flush st).dry = false ∧ has (step g 40 .flush st) 4 (·.left.isSome) = true := by decide +kernel

end SvelteReactivity.Pkg07Reactivity14.Examples
