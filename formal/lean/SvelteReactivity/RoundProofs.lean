/-
  Annex D.1: the runs of one round (sec-processbatch) for an effect forest with no nesting
  (every effect is a top-level effect), where a run creates and destroys no effect.
-/
import SvelteReactivity.TraceProofs

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-- Every effect has no parent (sec-reactivity-effect-records): the effects are the top-level
  effects of the program, and a run of an effect creates no effect. -/
def Graph.Flat : Prop := ∀ e, g.parent e = none

/-- The teardowns that the effects return write no source (a teardown may write,
  sec-teardownwrite; Theorem D' excludes it). -/
def Graph.TdNoWrite : Prop := ∀ e acc p, g.teardown e acc = some p → p.NoWrite

theorem children_flat (hf : g.Flat) (e : Nat) : children g e = [] := by
  unfold children
  rw [List.filter_eq_nil_iff]
  intro c _
  simp [hf c]

theorem runEffect_flat (hf : g.Flat) (e : Nat) (st : St V) :
    runEffect g e st = if st.dead e = true then st else
      if (runBody g e st).exc = true then handleError g e (runBody g e st) else runBody g e st := by
  rw [runEffect_eq, children_flat g hf]; rfl

theorem destroyKids_flat (hf : g.Flat) (P : Nat → Bool) (e : Nat) (st : St V) :
    destroyKids g P e st = st := by
  unfold destroyKids; rw [children_flat g hf]; rfl

theorem runTd_nowrite : ∀ (p : Eff V) (st : St V), p.NoWrite → runTd g p st = st
  | .done, _, _ => rfl
  | .read _ k, st, h => by simp only [runTd]; exact runTd_nowrite _ st (h _)
  | .readU _ k, st, h => by simp only [runTd]; exact runTd_nowrite _ st (h _)
  | .throw, _, _ => rfl
  | .write _ _ _, _, h => absurd h (by simp [Eff.NoWrite])

theorem runTeardown_sched (htd : g.TdNoWrite) (d : Bool) (e : Nat) (st : St V) (hok : TdOK g st) :
    (runTeardown g d e st).sched = st.sched ∧ (runTeardown g d e st).again = st.again ∧
    (runTeardown g d e st).exc = st.exc := by
  unfold runTeardown
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i p hp
    obtain ⟨acc, hacc⟩ := hok e p hp
    rw [runTd_nowrite g p _ (htd e acc p hacc)]
    exact ⟨rfl, rfl, rfl⟩

theorem isDirtyEff_again (st : St V) (e : Nat) : (isDirtyEff g st e).2.again = st.again := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

theorem isDirtyEff_exc (st : St V) (e : Nat) : (isDirtyEff g st e).2.exc = st.exc := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

/-- Visiting an effect in a flat forest runs it at most once, and, if no effect and no
  teardown writes or throws, schedules nothing. -/
theorem visit_flat (hgr : g.Acyclic) (hrm : g.Std) (hf : g.Flat) (e : Nat) (he : e < g.nEff)
    (R : List Nat) (st : St V) (h : InvR g st (excR g st (e :: R))) :
    ((visit g st e).log = st.log ∨ (visit g st e).log = st.log ++ [e]) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st →
      (visit g st e).sched = st.sched ∧ (visit g st e).again = st.again ∧
      (visit g st e).exc = st.exc) := by
  have hag := isDirtyEff_again g st e
  have hex := isDirtyEff_exc g st e
  unfold visit
  split
  · exact ⟨Or.inl rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  rename_i hx0
  unfold excR at h; rw [ite_eq_right hx0] at h
  split
  · rename_i hl
    obtain ⟨hg, hc, hs, hef, hout⟩ := h
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := isDirtyEff_ok g hgr hrm st e hg hc hef
    have hlf := isDirtyEff_life g st e
    have hs1 : SchedInvR g (isDirtyEff g st e).2 (e :: R) := by
      intro x hx hlx
      have hlx' : st.live x = true := by rw [← St.life_live hlf]; exact hlx
      by_cases hxe : x = e
      · subst hxe
        cases hb : (isDirtyEff g st x).1
        · rw [p8 hb] at hx; exact absurd rfl hx
        · have := hs x (p9 hb).2 hlx'
          exact ⟨this.1, by rw [p5]; exact this.2⟩
      · rw [p7 x hxe] at hx
        have := hs x hx hlx'
        exact ⟨this.1, by rw [p5]; exact this.2⟩
    have hi : InvR g (isDirtyEff g st e).2 (e :: R) :=
      ⟨by rw [p1]; exact p2, p3, hs1, p4, fun x hx => by rw [St.life_dead hlf]; exact hout x hx⟩
    have hde : (isDirtyEff g st e).2.dead e = false := by
      rw [St.life_dead hlf]; simp [St.live] at hl; exact hl.1
    have htd : (isDirtyEff g st e).2.td = st.td := congrArg (fun x => x.2.2.2.2.1) hlf
    generalize isDirtyEff g st e = r at p1 p2 p3 p4 p5 p6 p7 p8 p9 hs1 hi hlf hde htd hag hex
    obtain ⟨b, st'⟩ := r
    simp only at p5 p6 hi hde htd hag hex ⊢
    cases b with
    | false => exact ⟨Or.inl p6, fun _ _ _ => ⟨p5, hag, hex⟩⟩
    | true =>
      simp only [ite_true]
      rw [runEffect_flat g hf, hde]
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨b1, _, b3, _⟩ := runBody_ok g hgr hrm e st' he hi hde
      have hB : (runBody g e st').log = st.log ++ [e] ∧ ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite →
          TdOK g st → (runBody g e st').sched = st.sched ∧ (runBody g e st').again = st.again ∧
          (runBody g e st').exc = st.exc) := by
        unfold runBody
        rw [destroyKids_flat g hf]
        obtain ⟨t1, t2, t3, _, _, _⟩ := runTeardown_ok g false e st' hi
        have hde2 : (runTeardown g false e st').dead e = false := by rw [t3]; exact hde
        obtain ⟨_, _, _, _, r5, r6, _⟩ :=
          runEff_ok g hgr hrm e he R _ hde2 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1
        refine ⟨?_, fun hw htdw hok => ?_⟩
        · show (runEff g e (runTeardown g false e st')).log = _
          rw [r5, t2.2.2.2.2, p6]
        · have t' := runTeardown_sched g htdw false e st' (fun x p hp => hok x p (by rw [← htd]; exact hp))
          refine ⟨?_, ?_, ?_⟩
          · show (runEff g e (runTeardown g false e st')).sched = _
            rw [(r6 (hw e)).1, t'.1, p5]
          · show (runEff g e (runTeardown g false e st')).again = _
            rw [(r6 (hw e)).2.1, t'.2.1, hag]
          · show (runEff g e (runTeardown g false e st')).exc = _
            rw [(r6 (hw e)).2.2, t'.2.2, hex]
      split
      · rename_i hx1
        obtain ⟨_, c2, _⟩ := handleError_ok g hrm e _ b1 (by rw [(b3 e (Nat.le_refl e)).1]; exact hde)
        refine ⟨Or.inr (by rw [c2.2.2.2.2, hB.1]), fun hw htdw hok => ?_⟩
        rw [(hB.2 hw htdw hok).2.2] at hx1
        exact absurd hx1 hx0
      · exact ⟨Or.inr hB.1, fun hw htdw hok => hB.2 hw htdw hok⟩
  · exact ⟨Or.inl rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem foldl_visit_flat (hgr : g.Acyclic) (hrm : g.Std) (hf : g.Flat) (R : List Nat) :
    ∀ (l : List Nat) (st : St V), (∀ e ∈ l, e < g.nEff) → InvR g st (excR g st (l ++ R)) →
    (∃ L, L.Sublist l ∧ (l.foldl (visit g) st).log = st.log ++ L) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st →
      (l.foldl (visit g) st).sched = st.sched ∧ (l.foldl (visit g) st).again = st.again ∧
      (l.foldl (visit g) st).exc = st.exc)
  | [], st, _, _ => ⟨⟨[], List.Sublist.slnil, by simp⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | e :: l, st, hl, h => by
    simp only [List.foldl_cons]
    obtain ⟨v5, v6⟩ := visit_flat g hgr hrm hf e (hl e (by simp)) (l ++ R) st h
    have hv := visit_ok g hgr hrm e (hl e (by simp)) (l ++ R) st h
    obtain ⟨⟨L, hL, hlog⟩, w6⟩ :=
      foldl_visit_flat hgr hrm hf R l (visit g st e) (fun x hx => hl x (by simp [hx])) hv
    refine ⟨?_, fun hw htd hok => ?_⟩
    · rcases v5 with v5 | v5
      · exact ⟨L, hL.cons e, by rw [hlog, v5]⟩
      · exact ⟨e :: L, hL.cons_cons e, by rw [hlog, v5]; simp⟩
    · have w := w6 hw htd ((visit_tr g st e).2 hok)
      have v := v6 hw htd hok
      exact ⟨by rw [w.1, v.1], by rw [w.2.1, v.2.1], by rw [w.2.2, v.2.2]⟩

/-- The runs of one step of a flush in a flat forest: a traversal runs effects that are not user
  effects, in tree order, each at most once, and, if the batch ends, its user effects run after
  them, in tree order, each at most once; with no write and no exception in effects and
  teardowns, the step schedules nothing and ends the batch. -/
theorem step_flat (hgr : g.Acyclic) (hrm : g.Std) (hf : g.Flat) {H : List Nat} (st : St V)
    (h : InvR g st H) :
    (∃ L1 L2, L1.Sublist (travList g) ∧ L2.Sublist (userList g) ∧
      (step g st).log = st.log ++ L1 ++ L2) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st → st.exc = false →
      (step g st).sched = [] ∧ (step g st).mid = false ∧ (pass g st).again = false ∧
      (step g st).exc = false) := by
  have h0 : InvR g { st with sched := [], again := false }
      (excR g { st with sched := [], again := false } (travList g ++ userList g)) := by
    obtain ⟨a, b, c, d, e⟩ := h
    refine InvR.toExc g ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
    have := c x hx hl
    exact ⟨this.1, Or.inr (mem_trav_user g this.1)⟩
  have hT : ∀ e ∈ travList g, e < g.nEff := fun e he => by
    simp [travList, List.mem_filter] at he; exact he.1
  obtain ⟨⟨L1, hL1, hlog1⟩, hs1⟩ := foldl_visit_flat g hgr hrm hf (userList g) (travList g) _ hT h0
  have h1 := foldl_visit_ok g hgr hrm (userList g) (travList g) _ hT h0
  have hok0 : TdOK g { st with sched := [], again := false } → TdOK g { pass g st with prev := fun _ => none } :=
    fun hok => (foldl_visit_tr g (travList g) { st with sched := [], again := false }).2 hok
  show (∃ L1 L2, L1.Sublist (travList g) ∧ L2.Sublist (userList g) ∧
      (if (pass g st).exc = true then pass g st else
        if (pass g st).again = true then { pass g st with mid := true }
        else commit g (pass g st)).log = st.log ++ L1 ++ L2) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st → st.exc = false →
      (if (pass g st).exc = true then pass g st else
        if (pass g st).again = true then { pass g st with mid := true }
        else commit g (pass g st)).sched = [] ∧
      (if (pass g st).exc = true then pass g st else
        if (pass g st).again = true then { pass g st with mid := true }
        else commit g (pass g st)).mid = false ∧ (pass g st).again = false ∧
      (if (pass g st).exc = true then pass g st else
        if (pass g st).again = true then { pass g st with mid := true }
        else commit g (pass g st)).exc = false)
  by_cases hpx : (pass g st).exc = true
  · rw [ite_eq_left hpx]
    refine ⟨⟨L1, [], hL1, List.nil_sublist _, by rw [List.append_nil]; exact hlog1⟩,
      fun hw htd hok hx => ?_⟩
    have h2 : (pass g st).exc = st.exc := (hs1 hw htd hok).2.2
    rw [h2, hx] at hpx; cases hpx
  rw [ite_eq_right hpx]
  have h1p : InvR g (pass g st) (userList g) := by
    have : excR g (pass g st) (userList g) = userList g := by unfold excR; rw [ite_eq_right hpx]
    have h1x : InvR g (pass g st) (excR g (pass g st) (userList g)) := h1
    rw [this] at h1x; exact h1x
  have h1' : InvR g { pass g st with prev := fun _ => none }
      (excR g { pass g st with prev := fun _ => none } (userRun g (pass g st) ++ [])) := by
    rw [List.append_nil]
    exact InvR.toExc g (h1p.userRun.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨⟨L2, hL2, hlog2⟩, hs2⟩ := foldl_visit_flat g hgr hrm hf [] _ _ (fun e he => mem_userRun g he) h1'
  constructor
  · cases (pass g st).again
    · refine ⟨L1, L2, hL1, hL2.trans List.filter_sublist, ?_⟩
      show (List.foldl (visit g) _ (userRun g _)).log = _
      rw [hlog2]; simp only; rw [← hlog1]; rfl
    · exact ⟨L1, [], hL1, List.nil_sublist _, by rw [List.append_nil]; exact hlog1⟩
  · intro hw htd hok hx
    have ha : (pass g st).again = false := (hs1 hw htd hok).2.1
    rw [ha]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, rfl, trivial, ?_⟩
    · show (List.foldl (visit g) _ (userRun g _)).sched = _
      rw [(hs2 hw htd (hok0 hok)).1]; exact (hs1 hw htd hok).1
    · show (List.foldl (visit g) _ (userRun g _)).exc = _
      rw [(hs2 hw htd (hok0 hok)).2.2]; exact (hs1 hw htd hok).2.2.trans hx

end

end SvelteReactivity
