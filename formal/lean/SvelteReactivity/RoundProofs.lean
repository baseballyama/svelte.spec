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
    runEffect g e st = if st.dead e = true then st else runBody g e st := by
  rw [runEffect_eq, children_flat g hf]; rfl

theorem destroyKids_flat (hf : g.Flat) (P : Nat → Bool) (e : Nat) (st : St V) :
    destroyKids g P e st = st := by
  unfold destroyKids; rw [children_flat g hf]; rfl

theorem runTd_nowrite : ∀ (p : Eff V) (st : St V), p.NoWrite → runTd g p st = st
  | .done, _, _ => rfl
  | .read _ k, st, h => by simp only [runTd]; exact runTd_nowrite _ st (h _)
  | .readU _ k, st, h => by simp only [runTd]; exact runTd_nowrite _ st (h _)
  | .write _ _ _, _, h => absurd h (by simp [Eff.NoWrite])

theorem runTeardown_sched (htd : g.TdNoWrite) (d : Bool) (e : Nat) (st : St V) (hok : TdOK g st) :
    (runTeardown g d e st).sched = st.sched := by
  unfold runTeardown
  split
  · rfl
  · rename_i p hp
    obtain ⟨acc, hacc⟩ := hok e p hp
    rw [runTd_nowrite g p _ (htd e acc p hacc)]

/-- Visiting an effect in a flat forest runs it at most once, and, if no effect and no
  teardown writes, schedules nothing. -/
theorem visit_flat (hgr : g.Acyclic) (hrm : g.variant = .spec) (hf : g.Flat) (e : Nat) (he : e < g.nEff)
    (R : List Nat) (st : St V) (h : InvR g st (e :: R)) :
    ((visit g st e).log = st.log ∨ (visit g st e).log = st.log ++ [e]) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st → (visit g st e).sched = st.sched) := by
  unfold visit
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
    generalize isDirtyEff g st e = r at p1 p2 p3 p4 p5 p6 p7 p8 p9 hs1 hi hlf hde htd
    obtain ⟨b, st'⟩ := r
    simp only at p5 p6 hi hde htd ⊢
    cases b with
    | false => exact ⟨Or.inl p6, fun _ _ _ => p5⟩
    | true =>
      simp only [ite_true]
      rw [runEffect_flat g hf, hde]
      simp only [Bool.false_eq_true, ite_false]
      unfold runBody
      rw [destroyKids_flat g hf]
      obtain ⟨t1, t2, t3, _, _, _⟩ := runTeardown_ok g false e st' hi
      have hde2 : (runTeardown g false e st').dead e = false := by rw [t3]; exact hde
      obtain ⟨_, _, _, _, r5, r6, _⟩ := runEff_ok g hgr hrm e he R _ hde2 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1
      refine ⟨Or.inr ?_, fun hw htdw hok => ?_⟩
      · show (runEff g e (runTeardown g false e st')).log = _
        rw [r5, t2.2.2.2.2, p6]
      · show (runEff g e (runTeardown g false e st')).sched = _
        rw [r6 (hw e), runTeardown_sched g htdw false e st' (fun x p hp => hok x p (by rw [← htd]; exact hp)), p5]
  · exact ⟨Or.inl rfl, fun _ _ _ => rfl⟩

theorem foldl_visit_flat (hgr : g.Acyclic) (hrm : g.variant = .spec) (hf : g.Flat) (R : List Nat) :
    ∀ (l : List Nat) (st : St V), (∀ e ∈ l, e < g.nEff) → InvR g st (l ++ R) →
    (∃ L, L.Sublist l ∧ (l.foldl (visit g) st).log = st.log ++ L) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st → (l.foldl (visit g) st).sched = st.sched)
  | [], st, _, _ => ⟨⟨[], List.Sublist.slnil, by simp⟩, fun _ _ _ => rfl⟩
  | e :: l, st, hl, h => by
    simp only [List.foldl_cons]
    obtain ⟨v5, v6⟩ := visit_flat g hgr hrm hf e (hl e (by simp)) (l ++ R) st h
    have hv := visit_ok g hgr hrm e (hl e (by simp)) (l ++ R) st h
    obtain ⟨⟨L, hL, hlog⟩, w6⟩ :=
      foldl_visit_flat hgr hrm hf R l (visit g st e) (fun x hx => hl x (by simp [hx])) hv
    refine ⟨?_, fun hw htd hok => by rw [w6 hw htd ((visit_tr g st e).2 hok), v6 hw htd hok]⟩
    rcases v5 with v5 | v5
    · exact ⟨L, hL.cons e, by rw [hlog, v5]⟩
    · exact ⟨e :: L, hL.cons_cons e, by rw [hlog, v5]; simp⟩

/-- The runs of one round in a flat forest: the effects that are not user effects, in tree
  order, then the user effects, in tree order, each at most once; with no write in effects
  and teardowns, the round schedules nothing. -/
theorem round_flat (hgr : g.Acyclic) (hrm : g.variant = .spec) (hf : g.Flat) {H : List Nat} (st : St V)
    (h : InvR g st H) :
    (∃ L1 L2, L1.Sublist (travList g) ∧ L2.Sublist (userList g) ∧
      (round g st).log = st.log ++ L1 ++ L2) ∧
    ((∀ x, (g.eff x).NoWrite) → g.TdNoWrite → TdOK g st → (round g st).sched = []) := by
  have h0 : InvR g { st with sched := [] } (travList g ++ userList g) := by
    obtain ⟨a, b, c, d, e⟩ := h
    refine ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
    have := c x hx hl
    exact ⟨this.1, Or.inr (mem_trav_user g this.1)⟩
  have hT : ∀ e ∈ travList g, e < g.nEff := fun e he => by
    simp [travList, List.mem_filter] at he; exact he.1
  obtain ⟨⟨L1, hL1, hlog1⟩, hs1⟩ := foldl_visit_flat g hgr hrm hf (userList g) (travList g) _ hT h0
  have h1 := foldl_visit_ok g hgr hrm (userList g) (travList g) _ hT h0
  have h1' : InvR g { (travList g).foldl (visit g) { st with sched := [] } with
      nsnap := some ((travList g).foldl (visit g) { st with sched := [] }).src }
      (userRun g ((travList g).foldl (visit g) { st with sched := [] }) ++ []) := by
    rw [List.append_nil]; exact h1.userRun.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨L2, hL2, hlog2⟩, hs2⟩ := foldl_visit_flat g hgr hrm hf [] _ _ (fun e he => mem_userRun g he) h1'
  refine ⟨⟨L1, L2, hL1, hL2.trans List.filter_sublist, ?_⟩, fun hw htd hok => ?_⟩
  · show (List.foldl (visit g) _ (userRun g _)).log = _
    rw [hlog2]; simp only; rw [hlog1]
  · have hok0 : TdOK g { st with sched := [] } := hok
    have hok1 := (foldl_visit_tr g (travList g) { st with sched := [] }).2 hok0
    show (List.foldl (visit g) _ (userRun g _)).sched = _
    rw [hs2 hw htd hok1]; simp only; rw [hs1 hw htd hok0]

end

end SvelteReactivity
