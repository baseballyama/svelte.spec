/-
  Annex D.1, package 07-reactivity-03: how often a teardown is called, effects without dependencies,
  and returned values that are not functions.

  * `teardown_once`, `teardown_has_run`, `destroyed_never_starts` (req reactivity.inv.teardown-once);
  * `non_function_return`, `non_function_no_teardown` (req reactivity.effect.non-function-return);
  * `no_dependencies`, `reads_nothing` (req reactivity.effect.no-dependencies).

  Clause references: sec-runeffect, sec-runteardown, sec-destroyeffect, sec-updatereaction, sec-isdirty,
  sec-scheduleeffect.
-/
import SvelteReactivity.Pkg07Reactivity03Reqs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

/-! ### The events of one effect -/

section events
variable {R : Type}

/-- Whether an event is one of the life of effect `e` (creation, start and end of a run, teardown,
  destruction). -/
def about (e : Nat) : MEv R → Bool
  | .create x _ _ | .start x _ | .stop x _ _ | .teardown x | .destroy x => decide (x = e)
  | .abort _ => false

/-- No event of the list concerns `e`. -/
def Silent (e : Nat) (l : List (MEv R)) : Prop := l.filter (about e) = []

theorem Silent.not_mem {e : Nat} {l : List (MEv R)} (h : Silent e l) {a : MEv R} (ha : about e a = true) : a ∉ l := by
  intro hm
  have : a ∈ l.filter (about e) := List.mem_filter.mpr ⟨hm, ha⟩
  rw [h] at this; cases this

theorem step_silent {e : Nat} {a : MEv R} (h : about e a = false) (p : Ph) : p.step e a = some p := by
  cases a <;> simp_all [about, Ph.step]

theorem go_silent {e : Nat} : ∀ {l : List (MEv R)}, Silent e l → ∀ p, Ph.go e p l = some p := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro h p
    unfold Silent at h
    cases ha : about e a with
    | true => rw [List.filter_cons_of_pos ha] at h; cases h
    | false =>
      rw [List.filter_cons_of_neg (by simp [ha])] at h
      rw [Ph.go, step_silent ha]; exact ih h p

/-- The first event of a list that concerns `e`. -/
theorem split_first (e : Nat) (l : List (MEv R)) :
    Silent e l ∨ ∃ a x b, l = a ++ x :: b ∧ Silent e a ∧ about e x = true := by
  induction l with
  | nil => exact .inl rfl
  | cons y l ih =>
    cases hy : about e y with
    | true => exact .inr ⟨[], y, l, rfl, rfl, hy⟩
    | false =>
      have hs : ∀ {a : List (MEv R)}, Silent e a → Silent e (y :: a) := by
        intro a ha; unfold Silent; rw [List.filter_cons_of_neg (by simp [hy])]; exact ha
      rcases ih with h | ⟨a, x, b, h1, h2, h3⟩
      · exact .inl (hs h)
      · exact .inr ⟨y :: a, x, b, by rw [h1]; rfl, hs h2, h3⟩

theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P []) (hs : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  have : ∀ m : List α, P m.reverse := by
    intro m
    induction m with
    | nil => exact h0
    | cons a m ih => rw [List.reverse_cons]; exact hs _ _ ih
  simpa using this l.reverse

/-- A run of `e` starts while a run of `e` has not ended (a re-entered effect). -/
def Reentered (e : Nat) (l : List (MEv R)) : Prop :=
  ∃ pre n a m post, l = pre ++ MEv.start e n :: a ++ MEv.start e m :: post ∧ ∀ td rq, MEv.stop e td rq ∉ a

theorem go_snoc {e : Nat} {p q : Ph} {l : List (MEv R)} {a : MEv R} (h : Ph.go e p (l ++ [a]) = some q) :
    ∃ p', Ph.go e p l = some p' ∧ p'.step e a = some q := by
  rw [Ph.go_append] at h
  cases hl : Ph.go e p l with
  | none => rw [hl] at h; cases h
  | some p' =>
    rw [hl] at h
    refine ⟨p', rfl, ?_⟩
    simp only [Option.bind, Ph.go] at h
    split at h
    · rename_i q' hq; cases h; exact hq
    · cases h

/-- The phase `re` is reached only by re-entering, and in the phases of a run in progress the run has
  not ended. -/
theorem go_re (e : Nat) (l : List (MEv R)) :
    (Ph.go e .none l = some .re → Reentered e l) ∧
    ((Ph.go e .none l = some .run ∨ Ph.go e .none l = some .goneRun) →
      ∃ pre n a, l = pre ++ MEv.start e n :: a ∧ ∀ td rq, MEv.stop e td rq ∉ a) := by
  induction l using snoc_ind with
  | h0 => constructor <;> intro h <;> simp [Ph.go] at h
  | hs l x ih =>
    have ext : Reentered e l → Reentered e (l ++ [x]) := by
      rintro ⟨pre, n, a, m, post, h1, h2⟩
      exact ⟨pre, n, a, m, post ++ [x], by rw [h1]; simp, h2⟩
    have extr : (∀ td rq, x ≠ MEv.stop e td rq) → (∃ pre n a, l = pre ++ MEv.start e n :: a ∧ ∀ td rq, MEv.stop e td rq ∉ a) →
        ∃ pre n a, l ++ [x] = pre ++ MEv.start e n :: a ∧ ∀ td rq, MEv.stop e td rq ∉ a := by
      rintro hx ⟨pre, n, a, h1, h2⟩
      refine ⟨pre, n, a ++ [x], by rw [h1]; simp, fun td rq hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 td rq hm
      · exact hx td rq (List.mem_singleton.mp hm).symm
    constructor
    · intro h
      obtain ⟨p, h1, h2⟩ := go_snoc h
      by_cases hp : p = .re
      · subst hp; exact ext (ih.1 h1)
      · cases x with
        | start y n =>
          simp only [Ph.step] at h2
          split at h2
          · rename_i hy; subst hy
            cases p <;> simp at h2 hp
            obtain ⟨pre, m, a, h3, h4⟩ := ih.2 (.inl h1)
            exact ⟨pre, m, a, n, [], by rw [h3], h4⟩
          · simp at h2; exact absurd h2 hp
        | abort _ => simp [Ph.step] at h2; exact absurd h2 hp
        | stop y td rq =>
          simp only [Ph.step] at h2
          split at h2
          · cases p <;> cases td <;> simp at h2 hp
          · simp at h2; exact absurd h2 hp
        | create _ _ _ | teardown _ | destroy _ =>
          simp only [Ph.step] at h2
          split at h2
          · cases p <;> simp at h2 hp
          · simp at h2; exact absurd h2 hp
    · intro h
      have hstep : ∃ p q, Ph.go e .none l = some p ∧ p.step e x = some q ∧ (q = .run ∨ q = .goneRun) := by
        rcases h with h | h <;> obtain ⟨p, h1, h2⟩ := go_snoc h
        · exact ⟨p, _, h1, h2, .inl rfl⟩
        · exact ⟨p, _, h1, h2, .inr rfl⟩
      obtain ⟨p, q, h1, h2, h3⟩ := hstep
      cases ha : about e x with
      | false =>
        rw [step_silent ha] at h2; cases h2
        refine extr (fun td rq hx => by subst hx; simp [about] at ha) (ih.2 ?_)
        rcases h3 with h3 | h3 <;> rw [h1, h3] <;> simp
      | true =>
        cases x <;> simp only [about, decide_eq_true_eq, Bool.false_eq_true] at ha <;> try subst ha
        case start n => exact ⟨l, n, [], rfl, by simp⟩
        case destroy =>
          refine extr (fun _ _ h => by cases h) (ih.2 ?_)
          cases p <;> simp [Ph.step] at h2 <;> subst h2 <;> simp_all
        case stop td rq => cases p <;> cases td <;> simp [Ph.step] at h2 <;> subst h2 <;> simp at h3
        all_goals cases p <;> simp [Ph.step] at h2 <;> subst h2 <;> simp at h3

theorem go_some {e : Nat} {p q : Ph} {a b : List (MEv R)} (h : Ph.go e p (a ++ b) = some q) :
    ∃ p', Ph.go e p a = some p' ∧ Ph.go e p' b = some q := by
  rw [Ph.go_append] at h
  cases hl : Ph.go e p a with
  | none => rw [hl] at h; cases h
  | some p' => rw [hl] at h; exact ⟨p', rfl, h⟩

theorem go_cons {e : Nat} {p q : Ph} {x : MEv R} {l : List (MEv R)} (h : Ph.go e p (x :: l) = some q) :
    ∃ p', p.step e x = some p' ∧ Ph.go e p' l = some q := by
  rw [Ph.go] at h
  cases hl : p.step e x with
  | none => rw [hl] at h; cases h
  | some p' => rw [hl] at h; exact ⟨p', rfl, h⟩

/-- A re-entered effect stays in the phase `re`. -/
theorem go_re_stays {e : Nat} {l : List (MEv R)} {q : Ph} (h : Ph.go e .re l = some q) : q = .re := by
  induction l with
  | nil => simp [Ph.go] at h; exact h.symm
  | cons x l ih =>
    obtain ⟨p, h1, h2⟩ := go_cons h
    have : p = .re := by
      cases x <;> simp only [Ph.step] at h1 <;> (try split at h1) <;> simp at h1 <;> exact h1.symm
    subst this; exact ih h2

/-- The automaton recognizes re-entered effects: the hypothesis `¬ Reentered` of the theorems below holds for an
  effect whose phase is another one. -/
theorem not_reentered {e : Nat} {l : List (MEv R)} {p : Ph} (h : Ph.go e .none l = some p) (hp : p ≠ .re) : ¬ Reentered e l := by
  rintro ⟨pre, n, a, m, post, rfl, ha⟩
  obtain ⟨p1, h1, h2⟩ := go_some h
  obtain ⟨p2, h3, h4⟩ := go_some h1
  obtain ⟨p3, h5, h6⟩ := go_cons h4
  obtain ⟨p4, h7, h8⟩ := go_cons h2
  have h4' : p4 ≠ .re := fun h => hp (go_re_stays (h ▸ h8))
  have key : ∀ (a : List (MEv R)), (∀ td rq, MEv.stop e td rq ∉ a) → ∀ p q, (p = .run ∨ p = .goneRun ∨ p = .re) → Ph.go e p a = some q →
      (q = .run ∨ q = .goneRun ∨ q = .re) := by
    intro a
    induction a with
    | nil => intro _ p q hp hq; simp [Ph.go] at hq; subst hq; exact hp
    | cons x a ih =>
      intro ha p q hp hq
      obtain ⟨p', i1, i2⟩ := go_cons hq
      refine ih (fun td rq hm => ha td rq (List.mem_cons_of_mem _ hm)) p' q ?_ i2
      cases hx : about e x with
      | false => rw [step_silent hx] at i1; cases i1; exact hp
      | true =>
        cases x <;> simp only [about, decide_eq_true_eq, Bool.false_eq_true] at hx <;> try subst hx
        case stop => exact absurd (List.mem_cons_self ..) (ha _ _)
        all_goals rcases hp with hp | hp | hp <;> subst hp <;> simp [Ph.step] at i1 <;> subst i1 <;> simp
  have h3' : p3 = .run ∨ p3 = .goneRun ∨ p3 = .re := by
    cases p2 <;> simp [Ph.step] at h5 <;> subst h5 <;> simp
  rcases key a ha p3 p1 h3' h6 with h | h | h <;> subst h <;> simp [Ph.step] at h7 <;> exact h4' h7.symm

end events

section
variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : OG V X R}

/-- **A teardown is called exactly once** (req reactivity.inv.teardown-once): let a run of effect `e` that ends
  return a teardown (`stop e true`), in the events of any reachable state, `e` not being re-entered. Then
  either no event of `e` has followed, `e` is not destroyed and still holds the teardown (so its next run
  or its destruction calls it: `rerun_order`, `teardown_on_destroy`); or the next event of `e` is the call
  of this teardown: it comes before the next run and before the destruction of `e`, and at once if
  `e` was destroyed during the run. Every later call of a teardown of `e` is that of a teardown that a
  later run returned (`teardown_has_run`), also if the following run throws. -/
theorem teardown_once (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} (hn : ¬ Reentered e st.m.ev)
    {pre post : List (MEv R)} {rq : Bool} (hs : st.m.ev = pre ++ MEv.stop e true rq :: post) :
    (Silent e post ∧ ∃ r, st.m.effs e = some r ∧ r.dead = false ∧ r.td.isSome = true) ∨
    ∃ a b, post = a ++ MEv.teardown e :: b ∧ Silent e a := by
  obtain ⟨_, p, h1, h2⟩ := life hg h e
  have hp : p ≠ .re := fun h' => hn ((go_re e _).1 (h' ▸ h1))
  rw [hs] at h1
  obtain ⟨p1, _, k1⟩ := go_some h1
  obtain ⟨p2, k2, k3⟩ := go_cons k1
  have hp2 : p2 = .held ∨ p2 = .owed := by
    have hr : p2 ≠ .re := fun h' => hp (go_re_stays (h' ▸ k3))
    cases p1 <;> simp [Ph.step] at k2 <;> subst k2 <;> simp at hr ⊢
  rcases split_first e post with hsil | ⟨a, x, b, h3, h4, h5⟩
  · rw [go_silent hsil] at k3; cases k3
    rcases hp2 with hp2 | hp2 <;> subst hp2
    · exact .inl ⟨hsil, h2.1⟩
    · exact h2.elim
  · refine .inr ⟨a, b, ?_, h4⟩
    rw [h3] at k3 ⊢
    obtain ⟨p3, k4, k5⟩ := go_some k3
    rw [go_silent h4] at k4; cases k4
    obtain ⟨p4, k6, _⟩ := go_cons k5
    cases x <;> simp only [about, decide_eq_true_eq, Bool.false_eq_true] at h5 <;> subst h5
    case teardown => rfl
    all_goals rcases hp2 with hp2 | hp2 <;> subst hp2 <;> simp [Ph.step] at k6

/-- **No teardown is called twice** (req reactivity.inv.teardown-once): every call of a teardown of `e` is preceded
  by the end of a run of `e` that returned a teardown, with no other event of `e` in between; so two calls
  belong to two runs, and a run that throws or returns no teardown is followed by none. -/
theorem teardown_has_run (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} (hn : ¬ Reentered e st.m.ev)
    {pre post : List (MEv R)} (hs : st.m.ev = pre ++ MEv.teardown e :: post) :
    ∃ a rq b, pre = a ++ MEv.stop e true rq :: b ∧ Silent e b := by
  obtain ⟨_, p, h1, hsh⟩ := life hg h e
  clear hsh
  have hp : p ≠ .re := fun h' => hn ((go_re e _).1 (h' ▸ h1))
  rw [hs] at h1
  obtain ⟨p1, k0, k1⟩ := go_some h1
  obtain ⟨p2, k2, k3⟩ := go_cons k1
  have hp1 : p1 = .held ∨ p1 = .owed := by
    have hr : p2 ≠ .re := fun h' => hp (go_re_stays (h' ▸ k3))
    cases p1 <;> simp [Ph.step] at k2 <;> subst k2 <;> simp at hr ⊢
  have key : ∀ l : List (MEv R), ∀ q, Ph.go e .none l = some q → (q = .held ∨ q = .owed) →
      ∃ a rq b, l = a ++ MEv.stop e true rq :: b ∧ Silent e b := by
    intro l
    induction l using snoc_ind with
    | h0 => intro q hq h; simp [Ph.go] at hq; subst hq; simp at h
    | hs l x ih =>
      intro q hq hq'
      obtain ⟨q', j1, j2⟩ := go_snoc hq
      cases ha : about e x with
      | false =>
        rw [step_silent ha] at j2; cases j2
        obtain ⟨a, rq, b, i1, i2⟩ := ih _ j1 hq'
        refine ⟨a, rq, b ++ [x], by rw [i1]; simp, ?_⟩
        unfold Silent at *; rw [List.filter_append, i2]; simp [ha]
      | true =>
        cases x <;> simp only [about, decide_eq_true_eq, Bool.false_eq_true] at ha <;> try subst ha
        case stop td rq =>
          cases td with
          | true => exact ⟨l, rq, [], rfl, rfl⟩
          | false => cases q' <;> simp [Ph.step] at j2 <;> subst j2 <;> simp at hq'
        all_goals cases q' <;> simp [Ph.step] at j2 <;> subst j2 <;> simp at hq'
  exact key pre p1 k0 hp1

/-- **A destroyed effect does not run again** (req reactivity.inv.teardown-once): after the destruction of `e` no
  run of `e` starts. -/
theorem destroyed_never_starts (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} (hn : ¬ Reentered e st.m.ev)
    {pre post : List (MEv R)} (hs : st.m.ev = pre ++ MEv.destroy e :: post) : ∀ n, MEv.start e n ∉ post := by
  obtain ⟨_, p, h1, hsh⟩ := life hg h e
  clear hsh
  have hp : p ≠ .re := fun h' => hn ((go_re e _).1 (h' ▸ h1))
  rw [hs] at h1
  obtain ⟨p1, _, k1⟩ := go_some h1
  obtain ⟨p2, k2, k3⟩ := go_cons k1
  have key : ∀ (l : List (MEv R)) q, (q = .gone ∨ q = .goneRun ∨ q = .owed) → Ph.go e q l = some p → ∀ n, MEv.start e n ∉ l := by
    intro l
    induction l with
    | nil => intro _ _ _ n hm; cases hm
    | cons x l ih =>
      intro q hq hl n hm
      obtain ⟨q', i1, i2⟩ := go_cons hl
      have hq' : (q' = .gone ∨ q' = .goneRun ∨ q' = .owed) ∧ x ≠ MEv.start e n := by
        cases ha : about e x with
        | false => rw [step_silent ha] at i1; cases i1; exact ⟨hq, fun h => by subst h; simp [about] at ha⟩
        | true =>
          cases x <;> simp only [about, decide_eq_true_eq, Bool.false_eq_true] at ha <;> try subst ha
          case stop =>
            refine ⟨?_, fun h => by cases h⟩
            rcases hq with hq | hq | hq <;> subst hq <;> simp [Ph.step] at i1 <;> subst i1 <;> split <;> simp
          all_goals rcases hq with hq | hq | hq <;> subst hq <;> simp [Ph.step] at i1 <;> subst i1 <;> simp
      rcases List.mem_cons.mp hm with hm | hm
      · exact hq'.2 hm.symm
      · exact ih q' hq'.1 i2 n hm
  refine key post p2 ?_ k3
  have hr : p2 ≠ .re := fun h' => hp (go_re_stays (h' ▸ k3))
  cases p1 <;> simp [Ph.step] at k2 <;> subst k2 <;> simp at hr ⊢

/-! ### Returned values that are not functions -/

theorem setReq_rec {e : Nat} {b : Bool} {a : MS V X R} {x : Nat} {r : ER V X} (h : (setReq e b a).effs x = some r) :
    ∃ r1, a.effs x = some r1 ∧ r1.dead = r.dead ∧ r1.td = r.td ∧ r1.ran = r.ran ∧ r1.forced = r.forced ∧ r1.deps = r.deps := by
  rcases setReq_form e b a with h' | ⟨r0, hr, h'⟩ <;> rw [h'] at h
  · exact ⟨r, h, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hx : x = e
    · subst hx; simp [oset] at h; subst h; exact ⟨r0, hr, rfl, rfl, rfl, rfl, rfl⟩
    · simp [oset, hx] at h; exact ⟨r, h, rfl, rfl, rfl, rfl, rfl⟩

/-- **A returned value that is not callable is ignored** (req reactivity.effect.non-function-return): let the function
  of the effect whose run is in progress (`f`) return a value `v` that is not callable. The end of the run
  raises no exception, calls no teardown, and leaves the effect without a [[Teardown]]; the result is that
  of returning `undefined`. The next run and the destruction of the effect raise no TypeError either
  (`rerun_order`, `destroy_events`, which hold in the state reached here). -/
theorem non_function_return (hg : g.Std) {st : OS V X R} (h : Ok st) {f : Fr V X} {fs : List (Fr V X)}
    (hf : st.m.stk = f :: fs) {v : Rv V} (hv : v.callable = false) (n : Nat) :
    Ok (goO g (n + 1) (.exec (.ret v)) st) ∧
    goO g (n + 1) (.exec (.ret v)) st = goO g (n + 1) (.exec (.ret .undef)) st ∧
    (goO g (n + 1) (.exec (.ret v)) st).m.exc = st.m.exc ∧
    (∀ r, (goO g (n + 1) (.exec (.ret v)) st).m.effs f.e = some r → r.dead = false → r.td = none) ∧
    ((∃ r, st.m.effs f.e = some r) → (goO g (n + 1) (.exec (.ret v)) st).m.ev = st.m.ev ++ [MEv.stop f.e false f.rq]) := by
  have hc : v.callee = none := by cases v <;> simp_all [Rv.callable, Rv.callee]
  have hE : ∀ w : Rv V, w.callee = none → goO g (n + 1) (.exec (.ret w)) st = st.up (commitR g.mg none) := by
    intro w hw; rw [goO]; rw [commitO_nb hg, hw]
  refine ⟨h.go hg _ _ trivial trivial, by rw [hE v hc, hE .undef rfl], ?_, ?_, ?_⟩
  all_goals rw [hE v hc]
  · show (commitR g.mg none st.m).exc = _
    unfold commitR; rw [hf]; dsimp only
    rw [(setReq_same _ _ _).2.2.2]
    unfold commitRun; rw [hf]; dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · exact (schedule_q _ _).exc
        · rfl
  · intro r hr hd
    change (commitR g.mg none st.m).effs f.e = some r at hr
    unfold commitR at hr; rw [hf] at hr; dsimp only at hr
    obtain ⟨r1, h1, h2, h3, _⟩ := setReq_rec hr
    rw [← h3]; rw [← h2] at hd
    clear hr h2 h3
    unfold commitRun at h1; rw [hf] at h1; dsimp only at h1
    split at h1
    · rename_i h0; rw [h0] at h1; cases h1
    · rename_i q hq
      split at h1
      · rename_i hqd; dsimp only at h1; rw [hq] at h1; cases h1; rw [hqd] at hd; cases hd
      · split at h1
        · rw [(schedule_q _ _).effs] at h1; simp [oset] at h1; subst h1; rfl
        · simp [oset] at h1; subst h1; rfl
  · rintro ⟨r, hr⟩
    show (commitR g.mg none st.m).ev = _
    unfold commitR; rw [hf]; dsimp only
    rw [(setReq_same _ _ _).1]
    unfold commitRun; rw [hf]; dsimp only
    rw [hr]; dsimp only
    split
    · rfl
    · split
      · rw [(schedule_q _ _).ev]; rfl
      · rfl

/-- **A run that returned no function is followed by no teardown** (req reactivity.effect.non-function-return): after a
  run of `e` that ended without a teardown (`stop e false`), the next event of `e` is not a teardown. -/
theorem non_function_no_teardown (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} (hn : ¬ Reentered e st.m.ev)
    {pre a post : List (MEv R)} {rq : Bool} {x : MEv R} (hs : st.m.ev = pre ++ MEv.stop e false rq :: a ++ x :: post)
    (ha : Silent e a) : x ≠ MEv.teardown e := by
  rintro rfl
  obtain ⟨_, p, h1, hsh⟩ := life hg h e
  clear hsh
  have hp : p ≠ .re := fun h' => hn ((go_re e _).1 (h' ▸ h1))
  rw [hs] at h1
  obtain ⟨p1, k0, k1⟩ := go_some h1
  obtain ⟨p2, _, k3⟩ := go_some k0
  obtain ⟨p3, k4, k5⟩ := go_cons k3
  rw [go_silent ha] at k5; cases k5
  obtain ⟨p4, k6, k7⟩ := go_cons k1
  have hr : p4 ≠ .re := fun h' => hp (go_re_stays (h' ▸ k7))
  cases p2 <;> simp [Ph.step] at k4 <;> subst k4 <;> simp [Ph.step] at k6 <;> subst k6 <;> exact hr rfl

/-! ### Effects without dependencies -/

/-- Effect `e` is not destroyed, no run of it is in progress, and its last run recorded no dependency. -/
def NoDeps (st : MS V X R) (e : Nat) : Prop :=
  runsOf st e = 0 ∧ ∃ r, st.effs e = some r ∧ r.dead = false ∧ r.ran = true ∧ r.forced = false ∧ r.deps = []

/-- An operation that does not concern `e`. -/
def Ke (e : Nat) (a b : MS V X R) : Prop :=
  (∀ r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.dead = r.dead ∧ r'.td = r.td ∧ r'.ran = r.ran ∧
    r'.forced = r.forced ∧ r'.deps = r.deps) ∧
  (runsOf a e = 0 → runsOf b e = 0) ∧ ∃ l, b.ev = a.ev ++ l ∧ Silent e l

theorem Ke.refl (e : Nat) (a : MS V X R) : Ke e a a :=
  ⟨fun r h => ⟨r, h, rfl, rfl, rfl, rfl, rfl⟩, id, [], by simp, rfl⟩

theorem Ke.trans {e : Nat} {a b c : MS V X R} (h : Ke e a b) (k : Ke e b c) : Ke e a c := by
  obtain ⟨h1, h2, l, h3, h4⟩ := h
  obtain ⟨k1, k2, m, k3, k4⟩ := k
  refine ⟨fun r hr => ?_, k2 ∘ h2, l ++ m, by rw [k3, h3, List.append_assoc], ?_⟩
  · obtain ⟨r1, a1, a2, a3, a4, a5, a6⟩ := h1 r hr
    obtain ⟨r2, b1, b2, b3, b4, b5, b6⟩ := k1 r1 a1
    exact ⟨r2, b1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
  · unfold Silent at *; rw [List.filter_append, h4, k4]; rfl

theorem Q.ke {a b : MS V X R} (h : Q a b) (e : Nat) : Ke e a b :=
  ⟨fun r hr => ⟨r, by rw [h.effs]; exact hr, rfl, rfl, rfl, rfl, rfl⟩, fun h' => by unfold runsOf at *; rw [h.stk]; exact h',
    [], by rw [h.ev]; simp, rfl⟩

/-- Replacing one record: that of another effect, or in fields that do not matter. -/
theorem Ke.rec {e x : Nat} {a b : MS V X R} {r r' : ER V X} (hr : a.effs x = some r) (hb : b.effs = oset a.effs x r')
    (hs : runsOf a e = 0 → runsOf b e = 0) {l : List (MEv R)} (hl : b.ev = a.ev ++ l) (hq : Silent e l)
    (he : x = e → r'.dead = r.dead ∧ r'.td = r.td ∧ r'.ran = r.ran ∧ r'.forced = r.forced ∧ r'.deps = r.deps) : Ke e a b := by
  refine ⟨fun q hq => ?_, hs, l, hl, hq⟩
  by_cases h : e = x
  · subst h; rw [hr] at hq; cases hq; exact ⟨r', by simp [hb, oset], he rfl⟩
  · exact ⟨q, by simp [hb, oset, h, hq], rfl, rfl, rfl, rfl, rfl⟩

theorem abortE_ke (g : MG V X R) (w : Why) (x e : Nat) (a : MS V X R) : Ke e a (abortE g w x a) := by
  rcases abortE_form g w x a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact Ke.refl _ _
  · refine Ke.trans ?_ (h.ke e)
    refine Ke.rec hr rfl id rfl rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem teardownE_ke (g : MG V X R) {x e : Nat} (hx : x ≠ e) (a : MS V X R) : Ke e a (teardownE g x a) := by
  rcases teardownE_form g x a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact Ke.refl _ _
  · refine Ke.trans ?_ (h.ke e)
    refine Ke.rec hr rfl id rfl (by simp [Silent, about, hx]) ?_; exact fun h => absurd h hx

theorem startRun_ke (g : MG V X R) {x e : Nat} (hx : x ≠ e) (a : MS V X R) : Ke e a (startRun g x a) := by
  unfold startRun; dsimp only; split
  · rename_i r hr
    refine (abortE_ke g .rerun x e a).trans ?_
    refine Ke.rec hr rfl (fun h => ?_) rfl (by simp [Silent, about, hx]) ?_
    · unfold runsOf at *; simp [hx, h]
    · exact fun h => absurd h hx
  · exact abortE_ke g _ _ _ _

theorem unlink_ke (x e : Nat) (a : MS V X R) : Ke e a (unlink x a) := by
  unfold unlink; split
  · split
    · split
      · rename_i r hr; refine Ke.rec hr rfl id (l := []) (by simp) rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Ke.refl _ _
    · exact Ke.refl _ _
  · exact Ke.refl _ _

theorem kill_ke {x e : Nat} (hx : x ≠ e) (a : MS V X R) : Ke e a (kill x a) := by
  unfold kill; split
  · rename_i r hr
    refine Ke.rec hr rfl id rfl (by simp [Silent, about, hx]) ?_; exact fun h => absurd h hx
  · exact Ke.refl _ _

theorem commitRun_ke (g : MG V X R) (td : Option (List (Nat × V))) {e : Nat} (a : MS V X R) (h0 : runsOf a e = 0) :
    Ke e a (commitRun g td a) := by
  unfold commitRun; split
  · exact Ke.refl _ _
  · rename_i f fs hs
    have hf : f.e ≠ e := by
      rintro rfl; unfold runsOf at h0; rw [hs] at h0; simp at h0
    have hr : ∀ b : MS V X R, b.stk = passW g f a fs → runsOf b e = 0 := by
      intro b hb; unfold runsOf at *; rw [hb, passW_e]; rw [hs] at h0; simpa [hf] using h0
    dsimp only
    split
    · exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, fun _ => hr _ rfl, [], by simp, rfl⟩
    · rename_i r hre
      split
      · split
        · refine Ke.trans ?_ ((wrList_q g _ _).ke e)
          exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, fun _ => hr _ rfl, _, List.append_assoc _ _ _, by simp [Silent, about, hf]⟩
        · exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, fun _ => hr _ rfl, _, rfl, by simp [Silent, about, hf]⟩
      · have hre' : a.effs f.e = some r := hre
        split
        · refine Ke.trans ?_ ((schedule_q _ _).ke e)
          refine Ke.rec hre' rfl (fun _ => hr _ rfl) rfl (by simp [Silent, about, hf]) ?_; exact fun h => absurd h hf
        · refine Ke.rec hre' rfl (fun _ => hr _ rfl) rfl (by simp [Silent, about, hf]) ?_; exact fun h => absurd h hf

theorem abruptRun_ke {e : Nat} (a : MS V X R) (h0 : runsOf a e = 0) : Ke e a (abruptRun a) := by
  unfold abruptRun; split
  · exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, id, [], by simp, rfl⟩
  · rename_i f fs hs
    have hf : f.e ≠ e := by
      rintro rfl; unfold runsOf at h0; rw [hs] at h0; simp at h0
    have hr : ∀ b : MS V X R, b.stk = fs → runsOf b e = 0 := by
      intro b hb; unfold runsOf at *; rw [hb]; rw [hs] at h0; simpa [hf] using h0
    dsimp only
    split
    · exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, fun _ => hr _ rfl, _, rfl, by simp [Silent, about, hf]⟩
    · rename_i r hre
      split
      · exact ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, fun _ => hr _ rfl, _, rfl, by simp [Silent, about, hf]⟩
      · have hre' : a.effs f.e = some r := hre
        refine Ke.rec hre' rfl (fun _ => hr _ rfl) rfl (by simp [Silent, about, hf]) ?_; exact fun h => absurd h hf

theorem createP_ke {e : Nat} (p : Option Nat) (t : Nat) (a : MS V X R) (h : e < a.next) : Ke e a (createP p t a) :=
  ⟨fun r hr => ⟨r, by simp [createP, oset, show e ≠ a.next by omega, hr], rfl, rfl, rfl, rfl, rfl⟩, id, _, rfl,
    by simp [Silent, about, show a.next ≠ e by omega]⟩

theorem attach_ke (p : Option Nat) (c e : Nat) (a : MS V X R) : Ke e a (attach p c a) := by
  unfold attach; split
  · split
    · rename_i r hr; refine Ke.rec hr rfl id (l := []) (by simp) rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Ke.refl _ _
  · exact Ke.refl _ _

theorem detach_ke (c e : Nat) (a : MS V X R) : Ke e a (detach c a) := by
  unfold detach; split
  · rename_i r hr; refine Ke.rec hr rfl id (l := []) (by simp) rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Ke.refl _ _

theorem clearKids_ke (c e : Nat) (a : MS V X R) : Ke e a (clearKids c a) := by
  unfold clearKids; split
  · rename_i r hr; refine Ke.rec hr rfl id (l := []) (by simp) rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Ke.refl _ _

theorem setReq_ke (x e : Nat) (b : Bool) (a : MS V X R) : Ke e a (setReq x b a) := by
  rcases setReq_form x b a with h | ⟨r, hr, h⟩ <;> rw [h]
  · exact Ke.refl _ _
  · refine Ke.rec hr rfl id (l := []) (by simp) rfl ?_; exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem markReq_ke (e : Nat) (a : MS V X R) : Ke e a (markReq a) := by
  unfold markReq; split
  · exact Ke.refl _ _
  · exact setReq_ke _ _ _ _

theorem commitR_ke (g : MG V X R) (td : Option (List (Nat × V))) {e : Nat} (a : MS V X R) (h0 : runsOf a e = 0) :
    Ke e a (commitR g td a) := by
  unfold commitR; split
  · exact commitRun_ke g td a h0
  · exact (commitRun_ke g td a h0).trans (setReq_ke _ _ _ _)

theorem abruptR_ke {e : Nat} (a : MS V X R) (h0 : runsOf a e = 0) : Ke e a (abruptR a) := by
  unfold abruptR; split
  · exact abruptRun_ke a h0
  · exact (abruptRun_ke a h0).trans (setReq_ke _ _ _ _)

/-- Since the events `ev0`, nothing happened to an effect without dependencies whose [[Teardown]] was `td`, or
  its teardown was called and it was destroyed. -/
def Quiet (e : Nat) (td : Option (List (Nat × V))) (ev0 : List (MEv R)) (st : MS V X R) : Prop :=
  ∃ l, st.ev = ev0 ++ l ∧ runsOf st e = 0 ∧ ∃ r, st.effs e = some r ∧
    ((r.dead = false ∧ r.td = td ∧ r.ran = true ∧ r.forced = false ∧ r.deps = [] ∧ Silent e l) ∨
     (r.dead = true ∧ r.td = none ∧ l.filter (about e) = (if td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e]))

theorem Quiet.ke {e : Nat} {td : Option (List (Nat × V))} {ev0 : List (MEv R)} {a b : MS V X R} (h : Quiet e td ev0 a)
    (k : Ke e a b) : Quiet e td ev0 b := by
  obtain ⟨l, h1, h2, r, h3, h4⟩ := h
  obtain ⟨k1, k2, m, k3, k4⟩ := k
  obtain ⟨r', b1, b2, b3, b4, b5, b6⟩ := k1 r h3
  refine ⟨l ++ m, by rw [k3, h1, List.append_assoc], k2 h2, r', b1, ?_⟩
  unfold Silent at *
  rw [List.filter_append, k4, List.append_nil, b2, b3, b4, b5, b6]
  exact h4

/-- The effect `e` is destroyed. -/
theorem Quiet.kill {e : Nat} {td : Option (List (Nat × V))} {ev0 : List (MEv R)} {a : MS V X R} (g : MG V X R)
    (h : Quiet e td ev0 a) (hd : ∀ r, (teardownE g e a).effs e = some r → r.dead = false) :
    Quiet e td ev0 (markDead e (teardownE g e a)) := by
  obtain ⟨l, h1, h2, r, h3, h4⟩ := h
  have hT : ∃ r', (teardownE g e a).effs e = some r' ∧ r'.dead = r.dead ∧ r'.td = none ∧ runsOf (teardownE g e a) e = 0 ∧
      (teardownE g e a).ev = a.ev ++ (if r.td.isSome then [MEv.teardown e] else []) := by
    rcases teardownE_form g e a with ⟨h', h''⟩ | ⟨q, hq, hs, h'⟩
    · rw [h', h'' r h3]; exact ⟨r, h3, rfl, h'' r h3, h2, by simp⟩
    · rw [h3] at hq; cases hq
      refine ⟨{ r with td := none }, by rw [h'.effs]; simp [oset], rfl, rfl, ?_, by rw [h'.ev, hs]; rfl⟩
      unfold runsOf at *; rw [h'.stk]; exact h2
  obtain ⟨r1, t1, t2, t3, t4, t5⟩ := hT
  rcases h4 with ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨d1, _⟩
  · obtain ⟨u1, u2, m, u3, u4⟩ := unlink_ke e e (teardownE g e a)
    obtain ⟨r2, v1, v2, v3, _⟩ := u1 r1 t1
    refine ⟨l ++ (if r.td.isSome then [MEv.teardown e] else []) ++ m ++ [MEv.destroy e], ?_, ?_, { r2 with dead := true }, ?_, .inr ⟨rfl, v3.trans t3, ?_⟩⟩
    · unfold markDead XM.kill; rw [v1]
      show (unlink e (teardownE g e a)).ev ++ _ = _
      rw [u3, t5, h1]; simp only [List.append_assoc]
    · unfold markDead XM.kill; rw [v1]; exact u2 t4
    · unfold markDead XM.kill; rw [v1]; simp [oset]
    · unfold Silent at *
      rw [List.filter_append, List.filter_append, List.filter_append, d6, u4, d2]
      cases td <;> simp [about]
  · have := hd r1 t1; rw [t2, d1] at this; cases this

theorem quiet_stable (hg : g.Std) (e : Nat) (td : Option (List (Nat × V))) (ev0 : List (MEv R)) :
    Stable g (fun st => NB st ∧ Quiet e td ev0 st.m) (fun x => x ≠ e) (fun _ => True) := by
  have lt : ∀ {st : MS V X R}, WF st → Quiet e td ev0 st → e < st.next := by
    rintro st hw ⟨_, _, _, r, h, _⟩; exact hw.lt h
  constructor
  case q => intro st m' hq h; exact ⟨h.1, h.2.ke (hq.ke e)⟩
  case exc => intro st h; exact ⟨h.1, h.2.ke ⟨fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, id, [], by simp [OS.up, raise], rfl⟩⟩
  case clear => intro st x h; exact ⟨h.1, h.2.ke (clearKids_ke x e _)⟩
  case attach => intro st p c h; exact ⟨h.1, h.2.ke (attach_ke p c e _)⟩
  case detach => intro st c h; exact ⟨h.1, h.2.ke (detach_ke c e _)⟩
  case abort => intro st c h; exact ⟨h.1, h.2.ke (abortE_ke g.mg _ c e _)⟩
  case tear => intro st x hx h; rw [tearO_nb h.1]; exact ⟨h.1, h.2.ke (teardownE_ke g.mg hx _)⟩
  case start => intro st x hx h _ _; rw [tearO_nb h.1]; exact ⟨h.1, h.2.ke ((teardownE_ke g.mg hx _).trans (startRun_ke g.mg hx _))⟩
  case kill =>
    intro st x _ h hd
    rw [tearO_nb h.1] at hd ⊢
    refine ⟨h.1, ?_⟩
    by_cases hx : x = e
    · subst hx; exact h.2.kill g.mg hd
    · exact h.2.ke ((teardownE_ke g.mg hx _).trans ((unlink_ke x e _).trans (kill_ke hx _)))
  case sig => intro st h; exact ⟨h.1, h.2.ke (markReq_ke e _)⟩
  case commit => intro st v h; rw [commitO_nb hg]; exact ⟨h.1, h.2.ke (commitR_ke g.mg _ _ h.2.choose_spec.2.1)⟩
  case abrupt => intro st h; exact ⟨h.1, h.2.ke (abruptR_ke _ h.2.choose_spec.2.1)⟩
  case user => intro st p t hw _ h; exact ⟨h.1, h.2.ke (createP_ke p t _ (lt hw h.2))⟩
  case sync =>
    intro st p t hw _ h
    have := lt hw h.2
    exact ⟨h.1, h.2.ke ((createP_ke p t _ this).trans (startRun_ke g.mg (by omega) _))⟩
  case ownNil => intro st k h; exact h
  case ownAdd => intro st k c r _ _ h; exact h
  case dirtyS =>
    rintro st x ⟨_, _, _, _, r, h1, h2⟩ hl hd rfl
    unfold MS.live at hl; rw [h1] at hl
    rcases h2 with ⟨_, _, h3, h4, h5, _⟩ | ⟨h2, _⟩
    · unfold isDirtyE at hd; rw [h1] at hd; simp [h3, h4, h5, checkDepsE] at hd
    · simp [h2] at hl
  all_goals intros; trivial

theorem quiet_init {st : OS V X R} {e : Nat} (h : Ok st) (hd : NoDeps st.m e) :
    ∃ r, st.m.effs e = some r ∧ NB st ∧ Quiet e r.td st.m.ev st.m := by
  obtain ⟨h1, r, h2, h3, h4, h5, h6⟩ := hd
  exact ⟨r, h2, h.nb, [], by simp, h1, r, h2, .inl ⟨h3, rfl, h4, h5, h6, rfl⟩⟩

/-- **An effect whose run recorded no dependency never runs again** (req reactivity.effect.no-dependencies): from any
  state in which `e` is such an effect (`reads_nothing`), whatever operations follow, no run of `e` starts;
  the events of `e` that follow are none, or the call of the teardown that its run returned, if any, and
  then its destruction. -/
theorem no_dependencies (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} (hd : NoDeps st.m e) (ops : List (Nat × TopOp V)) :
    ∃ r l, st.m.effs e = some r ∧ (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.ev = st.m.ev ++ l ∧
      (∀ n, MEv.start e n ∉ l) ∧
      ((Silent e l ∧ ∃ r', (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.effs e = some r' ∧ r'.dead = false ∧ r'.td = r.td) ∨
        (l.filter (about e) = (if r.td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e] ∧
          ∃ r', (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.effs e = some r' ∧ r'.dead = true)) := by
  obtain ⟨r, h1, h2⟩ := quiet_init (h.ok hg) hd
  have hst : ∀ s : OS V X R, NB s ∧ Quiet e r.td st.m.ev s.m → NB (s.up settle) ∧ Quiet e r.td st.m.ev (s.up settle).m := by
    rintro s ⟨a, b⟩
    refine ⟨a, b.ke ?_⟩
    obtain ⟨s1, s2, _, _, s5⟩ := settle_ev s.m
    refine ⟨fun q hq => ⟨q, by show (settle s.m).effs e = _; rw [s2]; exact hq, rfl, rfl, rfl, rfl, rfl⟩, fun h0 => ?_, [], by
      show (settle s.m).ev = _; rw [s1]; simp, rfl⟩
    show runsOf (settle s.m) e = 0
    rcases s5 with s5 | s5 <;> unfold runsOf at *
    · rw [s5]; rfl
    · rw [s5]; exact h0
  have key : ∀ (ops : List (Nat × TopOp V)) (s : OS V X R), OReach g s → (NB s ∧ Quiet e r.td st.m.ev s.m) →
      Quiet e r.td st.m.ev (ops.foldl (fun s op => runOp g op.1 op.2 s) s).m := by
    intro ops
    induction ops with
    | nil => exact fun s _ h => h.2
    | cons op ops ih =>
      intro s hs hq
      exact ih _ (.step op.1 op.2 hs) (runOp_inv (quiet_stable hg e r.td st.m.ev) hst op.1 op.2 s (oreach_wf hs) hq (fun _ _ _ => trivial)).2.2
  obtain ⟨l, k1, _, r', k2, k3⟩ := key ops st h h2
  refine ⟨r, l, h1, k1, fun n hm => ?_, ?_⟩
  · have hm' : MEv.start e n ∈ l.filter (about e) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
    rcases k3 with ⟨_, _, _, _, _, k3⟩ | ⟨_, _, k3⟩
    · rw [k3] at hm'; cases hm'
    · rw [k3] at hm'; split at hm' <;> simp at hm'
  · rcases k3 with ⟨a1, a2, _, _, _, a3⟩ | ⟨a1, _, a3⟩
    · exact .inl ⟨a3, r', k2, a1, a2⟩
    · exact .inr ⟨a3, r', k2, a1⟩

/-- The same for the rest of the operation in which the run ended (the enclosing runs and flush): any task of
  the machine, except a direct call of RunEffect of `e`, which only a flush that finds `e` dirty makes. -/
theorem no_dependencies_task (hg : g.Std) {st : OS V X R} (h : Ok st) {e : Nat} (hd : NoDeps st.m e) (n : Nat) (t : OT V X)
    (ht : t ≠ .runE e) (hb : TB g t st) :
    ∃ l, (goO g n t st).m.ev = st.m.ev ++ l ∧ (∀ k, MEv.start e k ∉ l) ∧
      ((∀ r', (goO g n t st).m.effs e = some r' → r'.dead = false) → NoDeps (goO g n t st).m e) := by
  obtain ⟨r, h1, h2⟩ := quiet_init h hd
  obtain ⟨l, k1, k0, r', k2, k3⟩ := (goO_inv (quiet_stable hg e r.td st.m.ev) n t st h.wf h2
    (by cases t <;> simp_all [TP]) hb).1.2.2.2
  refine ⟨l, k1, fun k hm => ?_, fun hl => ⟨k0, r', k2, ?_⟩⟩
  · have hm' : MEv.start e k ∈ l.filter (about e) := List.mem_filter.mpr ⟨hm, by simp [about]⟩
    rcases k3 with ⟨_, _, _, _, _, k3⟩ | ⟨_, _, k3⟩
    · rw [k3] at hm'; cases hm'
    · rw [k3] at hm'; split at hm' <;> simp at hm'
  · rcases k3 with ⟨a1, _, a2, a3, a4, _⟩ | ⟨a1, _⟩
    · exact ⟨a1, a2, a3, a4⟩
    · rw [hl r' k2] at a1; cases a1

theorem NoDeps.setReq {a : MS V X R} {e : Nat} (h : NoDeps a e) (x : Nat) (b : Bool) : NoDeps (setReq x b a) e := by
  obtain ⟨h1, r, h2, h3⟩ := h
  refine ⟨by unfold runsOf at *; rw [(setReq_same _ _ _).2.1]; exact h1, ?_⟩
  obtain ⟨r', k1, k2, _, k3, k4, k5⟩ := (setReq_ke x e b a).1 r h2
  exact ⟨r', k1, k2.trans h3.1, k3.trans h3.2.1, k4.trans h3.2.2.1, k5.trans h3.2.2.2⟩

/-- **An effect whose run read no signal records no dependency** (req reactivity.effect.no-dependencies): when a run of `f.e`
  that is not re-entered ends with no signal in its [[Reads]], normally or with an exception, the effect
  is in the state `NoDeps`, unless it was destroyed during the run. It is so whatever the run wrote. -/
theorem reads_nothing (hg : g.Std) {st : OS V X R} {f : Fr V X} {fs : List (Fr V X)} (hf : st.m.stk = f :: fs)
    (hr : f.acc = []) (h1 : f.e ∉ fs.map Fr.e) {r : ER V X} (hr' : st.m.effs f.e = some r) (hd : r.dead = false)
    (hfo : r.forced = false) (n : Nat) :
    (∀ v, NoDeps (goO g (n + 1) (.exec (.ret v)) st).m f.e) ∧ NoDeps (goO g (n + 1) (.exec .throw) st).m f.e := by
  have h0 : (fs.map Fr.e).count f.e = 0 := List.count_eq_zero.mpr h1
  constructor
  · intro v
    rw [goO]; rw [commitO_nb hg]
    show NoDeps (commitR g.mg v.callee st.m) f.e
    unfold commitR; rw [hf]; refine NoDeps.setReq ?_ _ _
    unfold commitRun; rw [hf]; dsimp only; rw [hr']; dsimp only; rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [hr]
    split
    · refine ⟨?_, ?_⟩
      · unfold runsOf; rw [(schedule_q _ _).stk]; show ((passW g.mg f st.m fs).map Fr.e).count f.e = 0; rw [passW_e]; exact h0
      · rw [(schedule_q _ _).effs]; exact ⟨{ r with deps := [], ran := true, td := v.callee, req := f.rq, forced := f.ws.any (fun _ => false) }, by simp [oset, hd], hd, rfl, by simp, rfl⟩
    · refine ⟨?_, ?_⟩
      · unfold runsOf; show ((passW g.mg f st.m fs).map Fr.e).count f.e = 0; rw [passW_e]; exact h0
      · exact ⟨{ r with deps := [], ran := true, td := v.callee, req := f.rq, forced := f.ws.any (fun _ => false) }, by simp [oset, hd], hd, rfl, by simp, rfl⟩
  · rw [goO]
    show NoDeps (abruptR st.m) f.e
    unfold abruptR; rw [hf]; refine NoDeps.setReq ?_ _ _
    unfold abruptRun; rw [hf]; dsimp only; rw [hr']; dsimp only; rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨h0, { r with deps := f.acc, ran := true, req := f.rq }, by simp [oset, hd], hd, rfl, hfo, hr⟩

end

end SvelteReactivity.Pkg07Reactivity03
