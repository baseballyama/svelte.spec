/-
  Annex D.1, package 05-derived-effects-06: effects that write (effect.self-invalidation).

  `u` is the state in which the function of the effect starts, `runEff g e u` the state when its run
  ends (steps 5 to 8 of sec-updatereaction). Since only the function of `e` writes in between, a
  source that has another version in the second state was changed by `e`.

  * `self_write_dirty`: if the run recorded such a source, `e` is `dirty` and scheduled.
  * `pure_writer_clean`: if the run recorded no signal that depends on such a source, `e` is clean
    and its dependencies are current.
  * `self_invalidation`, `pure_writer`: the same for a run in a flush, with what the rest of the
    flush does.

  Clause references: sec-updatereaction, sec-scheduleselfinvalidation, sec-scheduleeffect,
  sec-markreactions, sec-effect-ordering.
-/
import SvelteReactivity.Pkg05DerivedEffects06Observed

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (Q : St V → List Nat)

/-! ### The writes of a run -/

/-- The writes that UpdateReaction collects (`ws`, sec-updatereaction) are those that changed a
  source: every source whose version the function changed is in the list, and every source added to
  the list has a newer version. -/
theorem execEff_ws (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    st.effStatus e = .clean → VB st →
    (execEff g e p acc ws st).1.effStatus e = .clean ∧
    (∀ i ∈ ws, i ∈ (execEff g e p acc ws st).2.2) ∧
    (∀ i, (execEff g e p acc ws st).1.src.ver i ≠ st.src.ver i → i ∈ (execEff g e p acc ws st).2.2) ∧
    (∀ i ∈ (execEff g e p acc ws st).2.2, i ∈ ws ∨ (execEff g e p acc ws st).1.src.ver i ≠ st.src.ver i)
  | .done, _, _, _, h, _ => ⟨h, fun _ h => h, fun _ h => absurd rfl h, fun _ h => Or.inl h⟩
  | .throw, _, _, _, h, _ => ⟨h, fun _ h => h, fun _ h => absurd rfl h, fun _ h => Or.inl h⟩
  | .read s k, acc, ws, st, h, hv => by
    simp only [execEff]
    exact execEff_ws e (k _) _ ws { st with ds := (getEff g st.src [sigs acc ++ [s]] s st.ds).1 } h
      (fun i => Nat.le_trans (hv i) (getEff_wv g st.src _ _ _))
  | .readU s k, acc, ws, st, h, hv => by
    simp only [execEff]
    exact execEff_ws e (k _) _ ws { st with ds := (getU g st.src [sigs acc] s st.ds).1 } h
      (fun i => Nat.le_trans (hv i) (getU_wv g st.src _ _ _))
  | .write i v next, acc, ws, st, h, hv => by
    simp only [execEff]
    have h1 : (setBy g e st i v).effStatus e = .clean := by rw [setBy_status]; exact h
    have hfr := setBy_fr g e st i v
    have hv1 := hfr.vb hv
    by_cases hs : g.srcEquals i v (st.src.val i) = true
    · have hws : (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean
          then ws ++ [i] else ws) = ws := by simp [hs]
      rw [hws, setBy_self g e st i v hs]
      exact execEff_ws e next acc ws st h hv
    · have hws : (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean
          then ws ++ [i] else ws) = ws ++ [i] := by simp [hs, h1]
      rw [hws]
      obtain ⟨a, b, c, d⟩ := execEff_ws e next acc (ws ++ [i]) (setBy g e st i v) h1 hv1
      have hver : ∀ j, (setBy g e st i v).src.ver j = if j = i then st.ds.wv + 1 else st.src.ver j := by
        intro j
        rw [setBy_src, set_ne g st i v hs]
        by_cases hj : j = i
        · subst hj; simp [mark, bump]
        · simp [mark, bump, fset_ne _ _ hj, hj]
      refine ⟨a, fun j hj => b j (List.mem_append_left _ hj), fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hji : j = i
        · subst hji; exact b j (List.mem_append_right _ (by simp))
        · exact c j (by rw [hver j, ite_eq_right hji]; exact hj)
      · have hmono := (execEff_fr g e next acc (ws ++ [i]) (setBy g e st i v)).ver hv1 j
        have hvj := hv j
        rcases d j hj with d | d
        · rcases List.mem_append.mp d with d | d
          · exact Or.inl d
          · simp only [List.mem_singleton] at d
            subst d
            right
            rw [hver j] at hmono
            simp only [ite_true] at hmono
            omega
        · right
          have hh := hver j
          split at hh
          · rename_i e2; rw [hh] at hmono; omega
          · rw [← hh]; exact d

/-- ScheduleSelfInvalidation keeps an effect that is already `dirty`, and makes it `dirty` if it
  depends directly on a source of the list. -/
theorem selfInval_dirty (e : Nat) : ∀ (ws : List Nat) (st : St V),
    (st.effStatus e = .dirty ∧ e ∈ st.sched) ∨ (∃ i ∈ ws, directEff st (.src i) e = true) →
    (selfInval e ws st).effStatus e = .dirty ∧ e ∈ (selfInval e ws st).sched
  | [], st, h => by
    rcases h with h | ⟨i, hi, _⟩
    · exact h
    · simp at hi
  | i :: ws, st, h => by
    show (selfInval e ws (siStep e st i)).effStatus e = .dirty ∧ e ∈ (selfInval e ws (siStep e st i)).sched
    refine selfInval_dirty e ws _ ?_
    by_cases hd : directEff st (.src i) e = true
    · left; unfold siStep; rw [ite_eq_left hd]; simp [scheduleEffect]
    · rcases h with ⟨h1, h2⟩ | ⟨j, hj, hj2⟩
      · left; unfold siStep; rw [ite_eq_right hd]
        split
        · simp [scheduleEffect, h1]
        · exact ⟨h1, h2⟩
      · right
        rcases List.mem_cons.mp hj with hj | hj
        · subst hj; exact absurd hj2 hd
        · refine ⟨j, hj, ?_⟩
          rw [← hj2]
          unfold siStep; rw [ite_eq_right hd]
          split <;> rfl

/-! ### One run -/

theorem selfInval_exc (e : Nat) : ∀ (ws : List Nat) (st : St V), (selfInval e ws st).exc = st.exc
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).exc = st.exc
    rw [selfInval_exc e ws]
    unfold siStep
    split
    · rfl
    · split <;> rfl

/-- A run that does not throw, in parts: the state `r.1` at the end of the function (with the
  reads `r.2.1` and the writes `r.2.2`), the commit of the dependencies, and steps 7.c and 7.d of
  sec-updatereaction. -/
theorem runEff_normal (e : Nat) (u : St V) (hx : (runEff g e u).exc = false) :
    (execEff g e (g.eff e) [] [] (runStart e u)).1.exc = false ∧
    ∃ st4, st4 = recheck e (selfInvalIf e (execEff g e (g.eff e) [] [] (runStart e u)).2.1
        (execEff g e (g.eff e) [] [] (runStart e u)).2.2
        (commitEff g e (execEff g e (g.eff e) [] [] (runStart e u)).2.1
          (execEff g e (g.eff e) [] [] (runStart e u)).1)) ∧
      runEff g e u = { st4 with log := st4.log ++ [e], failed := st4.failed.filter (· ≠ e) } := by
  unfold runEff at hx ⊢
  generalize execEff g e (g.eff e) [] [] (runStart e u) = r at hx ⊢
  dsimp only at hx ⊢
  by_cases h : r.1.exc = true
  · rw [ite_eq_left h] at hx
    have : r.1.exc = false := hx
    rw [h] at this; cases this
  · rw [ite_eq_right h]
    exact ⟨by simpa using h, _, rfl, rfl⟩

/-- The sources and the deriveds of the state after a run, and the dependencies of `e`. -/
theorem steps7_frame (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (recheck e (selfInvalIf e acc ws st)).src = st.src ∧ (recheck e (selfInvalIf e acc ws st)).ds = st.ds ∧
    (recheck e (selfInvalIf e acc ws st)).effDeps = st.effDeps := by
  have h1 : ∀ (ws : List Nat) (st : St V), (selfInval e ws st).src = st.src ∧ (selfInval e ws st).ds = st.ds ∧
      (selfInval e ws st).effDeps = st.effDeps := by
    intro ws
    induction ws with
    | nil => intro st; exact ⟨rfl, rfl, rfl⟩
    | cons i ws ih =>
      intro st
      obtain ⟨a, b, c⟩ := ih (siStep e st i)
      show (selfInval e ws (siStep e st i)).src = _ ∧ (selfInval e ws (siStep e st i)).ds = _ ∧
        (selfInval e ws (siStep e st i)).effDeps = _
      rw [a, b, c]
      unfold siStep
      split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
  have h2 : (selfInvalIf e acc ws st).src = st.src ∧ (selfInvalIf e acc ws st).ds = st.ds ∧
      (selfInvalIf e acc ws st).effDeps = st.effDeps := by
    unfold selfInvalIf
    split
    · exact h1 ws st
    · exact ⟨rfl, rfl, rfl⟩
  unfold recheck
  split
  · exact h2
  · exact h2

/-- **A write to a dependency schedules the effect again** (effect.self-invalidation,
  sec-scheduleselfinvalidation). If the function of `e` changed the source `i` (its version is
  another one when the run ends) and the run recorded `i` as a dependency, whether it read `i`
  before or after writing it, then `e` is `dirty` and scheduled when the run ends. -/
theorem self_write_dirty (hgr : g.Acyclic) (hrm : g.Std) {R : List Nat} {e : Nat} (he : e < g.nEff)
    {u : St V} (hi : InvR g u (e :: R)) (hd : u.dead e = false) (hx : (runEff g e u).exc = false)
    {i : Nat} (hw : (runEff g e u).src.ver i ≠ u.src.ver i)
    (hr : .src i ∈ sigs ((runEff g e u).effDeps e)) :
    (runEff g e u).effStatus e = .dirty ∧ e ∈ (runEff g e u).sched := by
  obtain ⟨_, _, _, hef, _, _, _⟩ := runEff_ok g hgr hrm e he R u hd hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  have hde : (runEff g e u).dead e = false := by rw [St.life_dead (runEff_life g e u)]; exact hd
  simp only [sigs, List.mem_map] at hr
  obtain ⟨d, hdm, hds⟩ := hr
  have hrx := (hef.conn e hde d hdm).1
  obtain ⟨_, st4, h4, hr4⟩ := runEff_normal g e u hx
  obtain ⟨w1, _, w3, _⟩ := execEff_ws g e (g.eff e) [] [] (runStart e u) (by simp [runStart]) hi.1.srcVer
  rw [hr4] at hw hdm hrx ⊢
  generalize execEff g e (g.eff e) [] [] (runStart e u) = r at h4 w1 w3
  obtain ⟨f1, f2, f3⟩ := steps7_frame e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)
  rw [← h4] at f1 f2 f3
  have hw : st4.src.ver i ≠ u.src.ver i := hw
  have hdm : d ∈ st4.effDeps e := hdm
  have hrx : Rx.eff e ∈ st4.ds.rx d.sig := hrx
  have hiw : i ∈ r.2.2 := w3 i (by rw [f1] at hw; exact hw)
  have hdir : directEff (commitEff g e r.2.1 r.1) (.src i) e = true := by
    simp only [directEff, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨d, by rw [← f3]; exact hdm, hds, by rw [← f2, ← hds]; exact hrx⟩
  have hacc : r.2.1.isEmpty = false := by
    have : d ∈ (commitEff g e r.2.1 r.1).effDeps e := by rw [← f3]; exact hdm
    have hcv : commitVers g r.2.1 r.1 = r.2.1 := by unfold commitVers; rw [hrm.1]
    simp only [commitEff, fset_same, hcv] at this
    cases h : r.2.1 with
    | nil => rw [h] at this; simp at this
    | cons _ _ => rfl
  have hsi : selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1) =
      selfInval e r.2.2 (commitEff g e r.2.1 r.1) := by
    unfold selfInvalIf
    exact ite_eq_left ⟨w1, hacc, by cases h : r.2.2 with
      | nil => rw [h] at hiw; simp at hiw
      | cons _ _ => rfl⟩
  obtain ⟨k1, k2⟩ := selfInval_dirty e r.2.2 (commitEff g e r.2.1 r.1) (Or.inr ⟨i, hiw, hdir⟩)
  have h5 : st4 = selfInval e r.2.2 (commitEff g e r.2.1 r.1) := by
    rw [h4, hsi]
    unfold recheck
    exact ite_eq_right (fun h => by rw [k1] at h; cases h.1)
  show st4.effStatus e = .dirty ∧ e ∈ st4.sched
  rw [h5]; exact ⟨k1, k2⟩

theorem tainted_effDep {W : List Nat} {ds : DSt V} {s : Sig} (h : Tainted W ds s) :
    ∃ i ∈ W, s = .src i ∨ ∃ j, s = .der j ∧ DependsOn ds (.src i) j := by
  induction h with
  | src h => exact ⟨_, h, Or.inl rfl⟩
  | @der w d hm _ ih =>
    obtain ⟨i, hi, h | ⟨j, h1, h2⟩⟩ := ih
    · exact ⟨i, hi, Or.inr ⟨w, rfl, .direct hm h⟩⟩
    · exact ⟨i, hi, Or.inr ⟨w, rfl, .trans hm h1 h2⟩⟩

/-- **An effect is not scheduled by writes to what it does not depend on**
  (effect.self-invalidation). If the function of `e` changed no source on which the run depends
  (`EffDependsOn`: read directly, or by a derived that it read; a read inside Untrack is not
  recorded), then `e` is clean when the run ends, and every dependency is current: IsDirty has no
  reason in this run to run `e` again. -/
theorem pure_writer_clean (hgr : g.Acyclic) (hrm : g.Std) {R : List Nat} {e : Nat} (he : e < g.nEff)
    {u : St V} (hi : InvR g u (e :: R)) (hd : u.dead e = false) (hx : (runEff g e u).exc = false)
    (hw : ∀ i, (runEff g e u).src.ver i ≠ u.src.ver i → ¬ EffDependsOn (runEff g e u) (.src i) e) :
    (runEff g e u).effStatus e = .clean ∧ e ∉ (runEff g e u).failed ∧
    ∀ d ∈ (runEff g e u).effDeps e,
      curVer (runEff g e u).src (runEff g e u).ds d.sig = d.ver := by
  obtain ⟨_, _, _, hef, _, _, _⟩ := runEff_ok g hgr hrm e he R u hd hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  have hde : (runEff g e u).dead e = false := by rw [St.life_dead (runEff_life g e u)]; exact hd
  suffices hc : (runEff g e u).effStatus e = .clean ∧ e ∉ (runEff g e u).failed from
    ⟨hc.1, hc.2, fun d hdm => ((hef.clean e he hde hc.1 hc.2).2 d hdm).1⟩
  have hs0 : SchedInvR g (runStart e u) R := by
    intro x hx hl
    by_cases hxe : x = e
    · subst hxe; simp [runStart] at hx
    · simp only [runStart, fset_ne _ _ hxe] at hx
      have := hi.2.2.1 x hx hl
      refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
      simp only [List.mem_cons] at m
      exact m.resolve_left hxe
  have h0 : RunInv g e R [] (runStart e u) [] [] := by
    have hef := hi.2.2.2.1
    refine ⟨hi.1, hi.2.1, hs0, ⟨hef.ver, hef.ghost, hef.conn, ?_, hef.trace, hef.exact, ?_⟩,
      fun d hd => by simp at hd, fun _ i hi => by simp at hi⟩
    · intro x hx hdx hcl hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.clean x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hcl) (fun h => hX (Or.inr h))
    · intro x hx hdx hst hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.ran x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hst) (fun h => hX (Or.inr h))
  obtain ⟨W, ri, _, d1, _, _⟩ := execEff_ok g hgr hrm e R (g.eff e) [] [] [] _ h0
  obtain ⟨_, st4, h4, hr4⟩ := runEff_normal g e u hx
  obtain ⟨w1, _, _, w4⟩ := execEff_ws g e (g.eff e) [] [] (runStart e u) (by simp [runStart]) hi.1.srcVer
  have hlf := execEff_life g e (g.eff e) [] [] (runStart e u)
  rw [hr4] at hw ⊢
  generalize execEff g e (g.eff e) [] [] (runStart e u) = r at h4 w1 w4 ri d1 hlf
  obtain ⟨f1, f2, f3⟩ := steps7_frame e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)
  rw [← h4] at f1 f2 f3
  have hcv : commitVers g r.2.1 r.1 = r.2.1 := by unfold commitVers; rw [hrm.1]
  have hdeps : st4.effDeps e = r.2.1 := by rw [f3]; simp [commitEff, hcv]
  have hold : ∀ s ∈ sigs (r.1.effDeps e), Rx.eff e ∈ r.1.ds.rx s := by
    intro s hs
    simp only [sigs, List.mem_map] at hs
    obtain ⟨d, hdm, rfl⟩ := hs
    exact (ri.eff.conn e (by rw [St.life_dead hlf]; exact hd) d hdm).1
  obtain ⟨keep, _⟩ := linkEff_spec g hrm e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds hold
  have hdsd : ∀ x, st4.ds.deps x = r.1.ds.deps x ∧ st4.ds.ver x = r.1.ds.ver x := by
    intro x; rw [f2]; exact ⟨(keep x).2.2.1, (keep x).2.1⟩
  have hnd : ∀ i ∈ r.2.2, ¬ EffDependsOn st4 (.src i) e := by
    intro i hiw
    refine hw i ?_
    show st4.src.ver i ≠ u.src.ver i
    rw [f1]
    exact (w4 i hiw).resolve_left (by simp)
  have hnd2 : ∀ i ∈ r.2.2, ¬ EffDependsOn (commitEff g e r.2.1 r.1) (.src i) e := by
    intro i hiw h
    apply hnd i hiw
    unfold EffDependsOn at h ⊢
    rw [f3, f2]; exact h
  -- step 7.c does nothing
  have hsi : selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1) = commitEff g e r.2.1 r.1 := by
    have : ∀ (l : List Nat), (∀ i ∈ l, i ∈ r.2.2) →
        selfInval e l (commitEff g e r.2.1 r.1) = commitEff g e r.2.1 r.1 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons i l ih =>
        intro hl
        have hni := hnd2 i (hl i (List.mem_cons_self ..))
        have ha : affEff (commitEff g e r.2.1 r.1) (.src i) e = false := by
          cases h : affEff (commitEff g e r.2.1 r.1) (.src i) e
          · rfl
          · exact absurd (affEff_dependsOn h) hni
        have hd' : directEff (commitEff g e r.2.1 r.1) (.src i) e = false := by
          cases h : directEff (commitEff g e r.2.1 r.1) (.src i) e
          · rfl
          · have := directEff_src h
            simp only [sigs, List.mem_map] at this
            obtain ⟨d, a, b⟩ := this
            exact absurd ⟨d, a, Or.inl b⟩ hni
        show selfInval e l (siStep e _ i) = _
        have : siStep e (commitEff g e r.2.1 r.1) i = commitEff g e r.2.1 r.1 := by
          unfold siStep; simp [ha, hd']
        rw [this]
        exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    unfold selfInvalIf
    split
    · exact this _ (fun _ h => h)
    · rfl
  -- step 7.d does nothing
  have hst : staleDeps (commitEff g e r.2.1 r.1) e = false := by
    simp only [staleDeps, List.any_eq_false, bne_iff_ne, ne_eq, Classical.not_not]
    intro d hdm
    have hdm' : d ∈ r.2.1 := by simpa [commitEff, hcv] using hdm
    have hcv2 : curVer (commitEff g e r.2.1 r.1).src (commitEff g e r.2.1 r.1).ds d.sig =
        curVer r.1.src r.1.ds d.sig := by
      cases d.sig with
      | src i => rfl
      | der j => exact (keep j).2.1
    rw [hcv2]
    rcases (ri.acc d hdm').2.2.1 with h | h
    · exact h
    · exfalso
      obtain ⟨i, hiW, h⟩ := tainted_effDep h
      apply hnd i (ri.ws w1 i hiW)
      refine ⟨d, by rw [hdeps]; exact hdm', h.imp id (fun ⟨j, h1, h2⟩ => ⟨j, h1, ?_⟩)⟩
      exact h2.congr (funext fun x => (hdsd x).1)
  have h5 : st4 = commitEff g e r.2.1 r.1 := by
    rw [h4, hsi]
    unfold recheck
    exact ite_eq_right (fun h => by rw [hst] at h; cases h.2)
  refine ⟨?_, ?_⟩
  · show st4.effStatus e = .clean
    rw [h5]; exact w1
  · show e ∉ st4.failed.filter (· ≠ e)
    simp

/-! ### A run in a flush -/

/-- The rest of a round after a visit of `e` consists of visits of other effects. -/
theorem visits_rest {P : St V → St V → Prop} (hsame : ∀ a b, Fe [] a b → P a b)
    (htrans : ∀ a b c, P a b → P b c → P a c) {e : Nat} (hvisit : ∀ a x, x ≠ e → P a (visit g a x))
    {st b : St V} (h : Visits g Q st e b) : P (visit g b e) (step g Q st) := by
  have hC : ∀ (g0 : Nat → Nat) (l : List Nat) (a : St V), e ∉ l → P a (l.foldl (visitC g g0) a) := by
    intro g0 l
    induction l with
    | nil => intro a _; exact hsame _ _ (Fe.refl _)
    | cons x l ih =>
      intro a hn
      simp only [List.mem_cons, not_or] at hn
      refine htrans _ _ _ ?_ (ih _ hn.2)
      unfold visitC
      split
      · exact hvisit a x (fun h => hn.1 h.symm)
      · exact hsame _ _ (Fe.refl _)
  have hV : ∀ (l : List Nat) (a : St V), e ∉ l → P a (l.foldl (visit g) a) := by
    intro l
    induction l with
    | nil => intro a _; exact hsame _ _ (Fe.refl _)
    | cons x l ih =>
      intro a hn
      simp only [List.mem_cons, not_or] at hn
      exact htrans _ _ _ (hvisit a x (fun h => hn.1 h.symm)) (ih _ hn.2)
  have hlast : ∀ (l1 l2 : List Nat), (l1 ++ e :: l2).Pairwise (· < ·) → e ∉ l2 := fun l1 l2 hs h =>
    Nat.lt_irrefl _ ((List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 e h)
  have hP : g.kind e ≠ .user → P (pass g st) (step g Q st) := by
    intro hku
    unfold step
    dsimp only
    split
    · exact hsame _ _ (Fe.refl _)
    · split
      · exact hsame _ _ (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl)
      · exact htrans _ _ _ (hsame (pass g st) { pass g st with prev := fun _ => none }
          (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl))
          (htrans _ _ _ (hC _ _ _ (fun h => hku (mem_userRun_kind g Q h).2)) (hsame _ (commit g Q (pass g st)) (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl)))
  cases h with
  | @trav l1 l2 hl =>
    have hku : g.kind e ≠ .user := by
      have : e ∈ travList g := by rw [hl]; simp
      simpa using (List.mem_filter.mp this).2
    refine htrans _ (pass g st) _ ?_ (hP hku)
    have hne := hlast l1 l2 (by rw [← hl]; exact List.Pairwise.sublist List.filter_sublist (range_lt _))
    have : pass g st = l2.foldl (visit g) (visit g (l1.foldl (visit g) { st with sched := [], again := false }) e) := by
      unfold pass; rw [hl, List.foldl_append, List.foldl_cons]
    rw [this]; exact hV _ _ hne
  | @user l1 l2 hx ha hl hg =>
    have hs : step g Q st = commit g Q (pass g st) := by unfold step; simp [hx, ha]
    rw [hs]
    refine htrans _ _ _ ?_ (hsame ((userRunQ g Q (pass g st)).foldl (visitC g (gen (pass g st)))
      { pass g st with prev := fun _ => none }) (commit g Q (pass g st)) (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl))
    rw [hl, List.foldl_append, List.foldl_cons]
    have : ∀ a, gen a e = gen (pass g st) e → visitC g (gen (pass g st)) a e = visit g a e := by
      intro a h; unfold visitC; exact ite_eq_left h
    rw [this _ hg]
    exact hC _ _ _ (hlast l1 l2 (by rw [← hl]; exact userRun_sorted g Q (List.Sublist.refl _)))

/-- The invariant at a visit. -/
theorem visits_inv (hgr : g.Acyclic) (hrm : g.Std) {st b : St V} {e : Nat} (hi : InvF g st)
    (h : Visits g Q st e b) (hx : b.exc = false) : e < g.nEff ∧ ∃ R, InvR g b (e :: R) := by
  cases h with
  | @trav l1 l2 hl =>
    have he : e ∈ travList g := by rw [hl]; simp
    refine ⟨by simp [travList, List.mem_filter] at he; exact he.1, l2 ++ userList g, ?_⟩
    have h0 : InvR g { st with sched := [], again := false }
        (excR g { st with sched := [], again := false } (l1 ++ (e :: (l2 ++ userList g)))) := by
      obtain ⟨a, b, c, d, f⟩ := hi
      refine InvR.toExc g ⟨a, b, fun x hx hlx => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, f⟩
      have := c x hx hlx
      refine ⟨this.1, Or.inr ?_⟩
      have hm := mem_trav_user g this.1
      rw [hl] at hm
      simpa using hm
    have h1 := foldl_visit_ok g hgr hrm _ l1 _ (fun x hx => by
      have : x ∈ travList g := by rw [hl]; exact List.mem_append_left _ hx
      simp [travList, List.mem_filter] at this; exact this.1) h0
    unfold excR at h1; rw [ite_eq_right (by simp [hx])] at h1; exact h1
  | @user l1 l2 hxp ha hl hg =>
    have he : e ∈ userRunQ g Q (pass g st) := by rw [hl]; simp
    refine ⟨(mem_userRun_kind g Q he).1, l2, ?_⟩
    have hiP := pass_ok g hgr hrm st hi
    unfold excR at hiP; rw [ite_eq_right (by simp [hxp])] at hiP
    have h0 : InvR g { pass g st with prev := fun _ => none }
        (excR g { pass g st with prev := fun _ => none } (l1 ++ (e :: l2))) := by
      rw [← hl]
      exact InvR.toExc g ((InvR.userRunQ g Q hiP).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h1 := foldl_visitC_ok g hgr hrm { pass g st with prev := fun _ => none } (e :: l2) l1
      { pass g st with prev := fun _ => none } [] (by simp)
      (Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp))
      (fun x hx => mem_userRun_kind g Q (st := pass g st) (by rw [hl]; exact List.mem_append_left _ hx)) h0
    unfold excR at h1
    rw [ite_eq_right (by
      have : (l1.foldl (visitC g (gen { pass g st with prev := fun _ => none }))
        { pass g st with prev := fun _ => none }).exc = false := hx
      simp [this])] at h1
    exact h1

/-- What follows the run of `e` in its visit when it did not throw: the creation and the first runs
  of its children (sec-createeffect), or nothing. -/
theorem runEffect_after (e : Nat) (st : St V) (hd : st.dead e = false) (hx : (runBody g e st).exc = false) :
    ∃ L, Fr g No L (runBody g e st) (runEffect g e st) ∧ ∀ b, Event.run e b ∉ L := by
  have key : ∃ L, Fr g No L (runBody g e st) (runEffect g e st) ∧ Kids g e L := by
    rw [runEffect_eq, ite_eq_right (by simp [hd])]
    generalize runBody g e st = st1 at hx
    rw [ite_eq_right (by simp [hx])]
    refine foldl_fr g (Kids g e) (Calm.kids g Calm.nil) (fun _ _ => Kids.append g) _ _ (fun a c hc => ?_) st1
    obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
    split
    · unfold createStep
      split
      · rename_i hdc
        split
        · exact ⟨[.create c], fresh_fr g c a hdc _ (fun _ h => List.mem_append_left _ h)
            (fun _ => List.mem_append_right _ (List.mem_singleton.mpr rfl)), trivial,
            fun x hx => by simp at hx; subst hx; exact hc2⟩
        · rename_i hk
          have hf : Fr g No [.create c] a (fresh c a) :=
            fresh_fr g c a hdc a.sched (fun _ h => h) (fun h => absurd h hk)
          obtain ⟨L, h2, Q', b', L2', hL, hq', ho', hl'⟩ := runEffect_seg g _ c (fresh c a) rfl (by simp [fresh])
          refine ⟨[.create c] ++ L, hf.trans h2, ?_, fun x hx => ?_⟩
          · subst hL
            show Own g [c] (Q' ++ .run c b' :: L2')
            refine Own.append g _ _ _ (Own.of_calm g _ _ hq') ⟨⟨List.mem_singleton.mpr rfl, hk⟩, ?_⟩
            exact Own.mono g L2' [] [c] (fun _ h => by simp at h) ho'
          · subst hL
            simp only [List.mem_append, List.mem_cons, Event.create.injEq, List.not_mem_nil, or_false,
              reduceCtorEq, false_or] at hx
            rcases hx with hx | hx | hx
            · subst hx; exact hc2
            · exact absurd rfl ((hq' _ hx).1 x)
            · exact Nat.lt_trans hc2 (hl' x hx)
      · exact ⟨[], Fr.refl _ _, Calm.kids g Calm.nil⟩
    · exact ⟨[], Fr.refl _ _, Calm.kids g Calm.nil⟩
  obtain ⟨L, h1, h2⟩ := key
  exact ⟨L, h1, fun b hb => Nat.lt_irrefl _ (h2.2 e (Own.run_mem g h2.1 hb).1)⟩

/-- The state in which the function of `e` starts in a run from `st`: its previous children are
  destroyed and its teardown has been called (steps 3 and 4 of sec-runeffect). -/
def beforeFn (e : Nat) (st : St V) : St V :=
  runTeardown g false e (destroyKids g (destroyable g e) e st)

theorem beforeFn_inv (hrm : g.Std) {R : List Nat} {e : Nat} {st : St V} (h : InvR g st R)
    (hd : st.dead e = false) : InvR g (beforeFn g e st) R ∧ (beforeFn g e st).dead e = false := by
  obtain ⟨k1, k2, _⟩ := destroyKids_ok g hrm (destroyable g e) e st h
  obtain ⟨t1, _, t3, _⟩ := runTeardown_ok g false e _ k1
  exact ⟨t1, by unfold beforeFn; rw [t3, k2.2.1 e (Nat.lt_succ_self e)]; exact hd⟩

/-- The invariant right before a visit runs `e` (as in `visit_ok`). -/
theorem isDirtyEff_inv (hgr : g.Acyclic) (hrm : g.Std) {R : List Nat} {e : Nat}
    {st : St V} (h : InvR g st (e :: R)) (hr : (isDirtyEff g st e).1 = true) :
    InvR g (isDirtyEff g st e).2 (e :: R) := by
  obtain ⟨hg, hc, hs, hef, hout⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, _, p7, p8, p9⟩ := isDirtyEff_ok g hgr hrm st e hg hc hef
  have hlf := isDirtyEff_life g st e
  refine ⟨by rw [p1]; exact p2, p3, fun x hx hlx => ?_, p4, fun x hx => by rw [St.life_dead hlf]; exact hout x hx⟩
  have hlx' : st.live x = true := by rw [← St.life_live hlf]; exact hlx
  by_cases hxe : x = e
  · subst hxe
    have := hs x (p9 hr).2 hlx'
    exact ⟨this.1, by rw [p5]; exact this.2⟩
  · rw [p7 x hxe] at hx
    have := hs x hx hlx'
    exact ⟨this.1, by rw [p5]; exact this.2⟩

/-- **Self-invalidation in a flush** (effect.self-invalidation, first sentence). A round of a flush
  visits the effect `e` from `b` and runs it; `a` is the state when its run ends without an
  exception. If its function changed a source `i` that the run recorded as a dependency, then `e`
  is `dirty` and scheduled in `a`, and if the flush settles, it runs again in the same flush (`C`
  are the events after the run), unless it is destroyed before. -/
theorem self_invalidation (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st b : St V} {e : Nat}
    (hi : InvF g st) (hv : Visits g Q st e b) (hx : b.exc = false) (hl : b.live e = true)
    (hrun : (isDirtyEff g b e).1 = true) {i : Nat}
    (hna : (runBody g e (isDirtyEff g b e).2).exc = false)
    (hw : (runBody g e (isDirtyEff g b e).2).src.ver i ≠ (beforeFn g e (isDirtyEff g b e).2).src.ver i)
    (hr : .src i ∈ sigs ((runBody g e (isDirtyEff g b e).2).effDeps e)) :
    ((runBody g e (isDirtyEff g b e).2).effStatus e = .dirty ∧
      e ∈ (runBody g e (isDirtyEff g b e).2).sched) ∧
    ∀ s, (step g Q st).exc = false → flushLoop g Q k n (step g Q st) = .ok s →
      ∃ C, s.ev = (runBody g e (isDirtyEff g b e).2).ev ++ C ∧ Touched e C := by
  obtain ⟨he, R, hib⟩ := visits_inv g Q hgr hrm hi hv hx
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  have hib' := isDirtyEff_inv g hgr hrm hib hrun
  have hd' : (isDirtyEff g b e).2.dead e = false := by
    rw [St.life_dead (isDirtyEff_life g b e)]; exact hl.1
  have hid : (isDirtyEff g b e).2.inert e = false := by
    rw [St.life_inert (isDirtyEff_life g b e)]; exact hl.2
  have hvis : visit g b e = runEffect g e (isDirtyEff g b e).2 := by
    unfold visit
    simp [hx, St.live, hl.1, hl.2, hrun]
  generalize (isDirtyEff g b e).2 = b' at *
  obtain ⟨hiu, hdu⟩ := beforeFn_inv g hrm hib' hd'
  have hdirty := self_write_dirty g hgr hrm he hiu hdu (by exact hna) (i := i) (by exact hw) (by exact hr)
  refine ⟨hdirty, fun s hsx hs => ?_⟩
  obtain ⟨L1, f1, _⟩ := runEffect_after g e b' hd' hna
  obtain ⟨L2, f2⟩ := visits_rest g Q (P := fun a b => ∃ L, Fe L a b) (fun _ _ h => ⟨_, h⟩)
    (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, h1.trans h2⟩)
    (fun a x _ => (visit_seg g a x).elim (fun L h => ⟨L, h.1.fe⟩)) hv
  rw [hvis] at f2
  have f3 := f1.fe.trans f2
  obtain ⟨L3, h3, h4⟩ := scheduled_runs_later g Q hgr hrm k n (step_ok g Q hgr hrm st hi) hsx
    (step_heldDone g Q st) hs
  refine ⟨(L1 ++ L2) ++ L3, by rw [h3, f3.ev, List.append_assoc], ?_⟩
  rw [touched_append]
  by_cases ht : Touched e (L1 ++ L2)
  · exact Or.inl ht
  · right
    obtain ⟨hia, _, hfr, _⟩ := runBody_ok g hgr hrm e b' he hib' hd'
    obtain ⟨hd1, hi1, _⟩ := hfr e (Nat.le_refl e)
    have keep := f3.eff hia.1.srcVer e (by rw [hd1]; exact hd') ht
    exact (h4 e (by simp [St.live, keep.dead, keep.inert, hi1, hid])).1 (keep.dirty hdirty.1)

/-- **Self-invalidation through a derived** (effect.self-invalidation, first sentence), in the same
  situation: if a signal that the run read, a source or a derived, no longer has the value that the
  run read (`d.val`) when the run ends, then `e` is not clean, and if the flush settles, `e` runs
  again in the same flush, or is destroyed, or the signal has the value that `e` read again. -/
theorem self_invalidation_value (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st b : St V} {e : Nat}
    (hi : InvF g st) (hv : Visits g Q st e b) (hx : b.exc = false) (hl : b.live e = true)
    (hrun : (isDirtyEff g b e).1 = true) {d : Dep V}
    (hna : (runBody g e (isDirtyEff g b e).2).exc = false)
    (hd : d ∈ (runBody g e (isDirtyEff g b e).2).effDeps e)
    (hval : d.val ≠ trueVal g (runBody g e (isDirtyEff g b e).2).src d.sig) :
    (runBody g e (isDirtyEff g b e).2).effStatus e ≠ .clean ∧
    ∀ s, (step g Q st).exc = false → flushLoop g Q k n (step g Q st) = .ok s →
      ∃ C, s.ev = (runBody g e (isDirtyEff g b e).2).ev ++ C ∧
        (Touched e C ∨ d.val = trueVal g s.src d.sig) := by
  obtain ⟨he, R, hib⟩ := visits_inv g Q hgr hrm hi hv hx
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  have hib' := isDirtyEff_inv g hgr hrm hib hrun
  have hd' : (isDirtyEff g b e).2.dead e = false := by
    rw [St.life_dead (isDirtyEff_life g b e)]; exact hl.1
  have hid : (isDirtyEff g b e).2.inert e = false := by
    rw [St.life_inert (isDirtyEff_life g b e)]; exact hl.2
  have hvis : visit g b e = runEffect g e (isDirtyEff g b e).2 := by
    unfold visit
    simp [hx, St.live, hl.1, hl.2, hrun]
  generalize (isDirtyEff g b e).2 = b' at *
  obtain ⟨hiu, hdu⟩ := beforeFn_inv g hrm hib' hd'
  obtain ⟨hia, _, hfr, _⟩ := runBody_ok g hgr hrm e b' he hib' hd'
  obtain ⟨hd1, hi1, _⟩ := hfr e (Nat.le_refl e)
  have hfl : e ∉ (runBody g e b').failed := by
    obtain ⟨_, st4, _, h⟩ := runEff_normal g e (beforeFn g e b') hna
    show e ∉ (runEff g e (beforeFn g e b')).failed
    rw [h]; simp
  have hnc : (runBody g e b').effStatus e ≠ .clean := by
    intro hc
    obtain ⟨hg, _, _, hef, _⟩ := hia
    obtain ⟨_, hdeps⟩ := hef.clean e he (by rw [hd1]; exact hd') hc hfl
    apply hval
    rw [← hef.ghost e d hd (hdeps d hd).1]
    cases hsg : d.sig with
    | src i => rfl
    | der j =>
      have := hg.ok_val hgr j ((hdeps d hd).2 j hsg)
      simp [curVal, trueVal, this]
  refine ⟨hnc, fun s hsx hs => ?_⟩
  obtain ⟨L1, f1, _⟩ := runEffect_after g e b' hd' hna
  obtain ⟨L2, f2⟩ := visits_rest g Q (P := fun a b => ∃ L, Fe L a b) (fun _ _ h => ⟨_, h⟩)
    (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, h1.trans h2⟩)
    (fun a x _ => (visit_seg g a x).elim (fun L h => ⟨L, h.1.fe⟩)) hv
  rw [hvis] at f2
  have f3 := f1.fe.trans f2
  obtain ⟨L3, h3, h4⟩ := scheduled_runs_later g Q hgr hrm k n (step_ok g Q hgr hrm st hi) hsx
    (step_heldDone g Q st) hs
  refine ⟨(L1 ++ L2) ++ L3, by rw [h3, f3.ev, List.append_assoc], ?_⟩
  rw [touched_append]
  by_cases ht : Touched e (L1 ++ L2)
  · exact Or.inl (Or.inl ht)
  · by_cases ht3 : Touched e L3
    · exact Or.inl (Or.inr ht3)
    · right
      have keep := f3.eff hia.1.srcVer e (by rw [hd1]; exact hd') ht
      have h5 := (h4 e (by simp [St.live, keep.dead, keep.inert, hi1, hid])).2.2
        (fun h => hfl (keep.failed.mp h)) ht3
      exact (h5.2 d (by rw [keep.deps]; exact hd)).2

/-- **An effect that writes what it does not depend on** (effect.self-invalidation, second
  sentence). In the same situation, if the function changed no source on which the run depends
  (a read inside Untrack is not recorded), then the run leaves `e` clean and unscheduled by its
  writes, and in the rest `C` of the flush, whatever its outcome, `e` does not run again, or, before
  it does, it is destroyed, or the visit that runs it, in a later round, finds a dependency that
  changed after the run (`Ended`). -/
theorem pure_writer (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st b : St V} {e : Nat}
    (hi : InvF g st) (hv : Visits g Q st e b) (hx : b.exc = false) (hl : b.live e = true)
    (hrun : (isDirtyEff g b e).1 = true)
    (hna : (runBody g e (isDirtyEff g b e).2).exc = false)
    (hw : ∀ i, (runBody g e (isDirtyEff g b e).2).src.ver i ≠ (beforeFn g e (isDirtyEff g b e).2).src.ver i →
      ¬ EffDependsOn (runBody g e (isDirtyEff g b e).2) (.src i) e) :
    (runBody g e (isDirtyEff g b e).2).effStatus e = .clean ∧
    ∃ C, (flushLoop g Q k n (step g Q st)).state.ev = (runBody g e (isDirtyEff g b e).2).ev ++ C ∧
      (¬ Touched e C ∨ 
        Ended g (VisitedAt g Q k n (step g Q st) e) e (runBody g e (isDirtyEff g b e).2) C) := by
  obtain ⟨he, R, hib⟩ := visits_inv g Q hgr hrm hi hv hx
  simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  have hib' := isDirtyEff_inv g hgr hrm hib hrun
  have hd' : (isDirtyEff g b e).2.dead e = false := by
    rw [St.life_dead (isDirtyEff_life g b e)]; exact hl.1
  have hvis : visit g b e = runEffect g e (isDirtyEff g b e).2 := by
    unfold visit
    simp [hx, St.live, hl.1, hl.2, hrun]
  generalize (isDirtyEff g b e).2 = b' at *
  obtain ⟨hiu, hdu⟩ := beforeFn_inv g hrm hib' hd'
  obtain ⟨hcl, _, hcur⟩ := pure_writer_clean g hgr hrm he hiu hdu (by exact hna) (by exact hw)
  obtain ⟨hia, _, hfr, _⟩ := runBody_ok g hgr hrm e b' he hib' hd'
  have hfresh : Fresh e (runBody g e b') :=
    ⟨hia.1.srcVer, by rw [(hfr e (Nat.le_refl e)).1]; exact hd', hcl, hcur⟩
  refine ⟨hcl, ?_⟩
  obtain ⟨L1, f1, f1'⟩ := runEffect_after g e b' hd' hna
  obtain ⟨L2, f2⟩ := visits_rest g Q (P := fun a b => ∃ L, Part g (VisitedAt g Q k n (step g Q st) e) e (runBody g e b') L a b)
    (fun _ _ h => ⟨_, same_part g h⟩) (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, h1.trans h2⟩)
    (fun a x hne => visit_part hfresh x a (fun h => absurd h hne)) hv
  rw [hvis] at f2
  obtain ⟨L3, f3⟩ := flushLoop_part g Q hfresh k n (step g Q st)
  have h := ((Part.of_norun (g := g) (a0 := runBody g e b') f1.fe f1').trans f2).trans f3
  refine ⟨_, h.1.ev, ?_⟩
  have := h.2 [] (Fe.refl _) (by simp [Touched])
  simpa using this

end

end SvelteReactivity.Pkg05DerivedEffects06
