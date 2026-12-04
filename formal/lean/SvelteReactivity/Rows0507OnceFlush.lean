/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): the
  run-once bound of reactivity.inv.termination through RunEffect with the children it creates,
  the traversal and RunUserEffects of each batch, and every flush from every reachable state of the
  base machine (`flush_runs_once`).

  Clause references: reactivity.inv.termination, sec-flush, sec-flushbatch, sec-processbatch,
  sec-traverseeffecttree, sec-runusereffects, sec-runeffect, sec-createeffect, sec-isdirty,
  sec-handleerror, sec-invokeerrorboundary.
-/
import SvelteReactivity.Rows0507OnceTree

namespace SvelteReactivity.Once

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-- IsDirty of an effect (step 4.b of sec-isdirty) brings deriveds up to date with
  UpdateDerived (sec-updatederived), which runs the function of each at most once. -/
theorem checkDepsTop_dfr (hgr : g.Acyclic) (hrm : g.Std) (σ : Src V) :
    ∀ (l : List (Dep V)) (ds : DSt V), Good g σ ds → ConnP NoP ds →
    DFr σ ds (checkDepsTop g σ l ds).2
  | [], _, _, _ => DFr.refl _ _
  | d :: rest, ds, hg, hc => by
    unfold checkDepsTop
    split
    · split
      · exact checkDepsTop_dfr hgr hrm σ rest ds hg hc
      · exact DFr.refl _ _
    · rename_i j _
      obtain ⟨g1, _, f1, _, _, _, p1, _⟩ := upd_ok hgr hrm [] j ds NoP hg hc (fun _ h => h.elim)
      dsimp only
      split
      · exact (DFr.of_frame f1).trans (checkDepsTop_dfr hgr hrm σ rest _ g1 p1)
      · exact DFr.of_frame f1

theorem isDirtyEff_dfr (hgr : g.Acyclic) (hrm : g.Std) (st : St V) (e : Nat)
    (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds) : DFr st.src st.ds (isDirtyEff g st e).2.ds := by
  unfold isDirtyEff
  split
  · exact DFr.refl _ _
  · exact DFr.refl _ _
  · split
    · exact DFr.refl _ _
    · dsimp only
      split
      · exact checkDepsTop_dfr g hgr hrm st.src _ st.ds hg hc
      · exact checkDepsTop_dfr g hgr hrm st.src _ st.ds hg hc

/-- CreateEffect (step 2 of sec-createeffect): a new effect, which has not run. -/
theorem fresh_ostep (st : St V) (c : Nat) : OStep st (fresh c st) := by
  refine ⟨rfl, DFr.refl _ _, fun r hr => ?_⟩
  refine ⟨[.create c], fset r c false, rfl, rfl, fun x hx => ?_⟩
  by_cases hxc : x = c
  · subst hxc; simp at hx
  · rw [fset_ne _ _ hxc] at hx
    simp only [fresh, fset_ne _ _ hxc]
    exact hr x hx

theorem fresh_tdns (st : St V) (c : Nat) (ht : TdNS st) : TdNS (fresh c st) := by
  intro x p hp
  by_cases hxc : x = c
  · subst hxc; simp [fresh] at hp
  · simp only [fresh, fset_ne _ _ hxc] at hp; exact ht x p hp

/-- Steps 3 to 8 of RunEffect (sec-runeffect) for an effect whose function and teardowns set no
  source: the children of step 3 are destroyed and the teardown called, which creates and runs
  nothing, then the run, which leaves the effect clean (`runEff_ns`) and changes no other
  status. -/
theorem runBody_ns (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) (e : Nat) (R : List Nat)
    (st : St V) (h : InvR g st (e :: R)) (hde : st.dead e = false) (ht : TdNS st) :
    TdNS (runBody g e st) ∧ (runBody g e st).effStatus e = .clean ∧
    (∀ x, st.effStatus x = .clean → (runBody g e st).effStatus x = .clean) ∧
    (∀ x, st.dead x = true → (runBody g e st).dead x = true) ∧ (runBody g e st).src = st.src ∧
    DFr st.src st.ds (runBody g e st).ds ∧ ∃ L b, (runBody g e st).ev = st.ev ++ L ++ [.run e b] ∧ ∀ x ∈ L, quietEv x = true := by
  obtain ⟨k1, k2, _⟩ := destroyKids_ok g hrm (destroyable g e) e st h
  obtain ⟨kq, kt⟩ := destroyKids_q g hrm (destroyable g e) e st ht
  generalize hs1 : destroyKids g (destroyable g e) e st = st1 at k1 k2 kq kt
  obtain ⟨t1, _, t3, _, _, _⟩ := runTeardown_ok g false e st1 k1
  obtain ⟨tq, tt⟩ := runTeardown_q g false e st1 kt
  generalize hs2 : runTeardown g false e st1 = st2 at t1 t3 tq tt
  have hde2 : st2.dead e = false := by rw [t3, k2.2.1 e (Nat.lt_succ_self e)]; exact hde
  have hst := runEff_ns g hgr hrm e R st2 hde2 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 (hns.1 e)
  have rl := runEff_life g e st2
  have q := kq.trans tq
  have rdead : (runEff g e st2).dead = st2.dead := St.life_dead rl
  have rtd : (runEff g e st2).td = st2.td := congrArg (fun x => x.2.2.2.2.1) rl
  have rev : (runEff g e st2).ev = st2.ev := congrArg (fun x => x.2.2.2.2.2.2) rl
  obtain ⟨L, hL, hq⟩ := q.ev
  unfold runBody
  dsimp only
  rw [hs1, hs2]
  obtain ⟨hst, hsrc, hdf⟩ := hst
  generalize runEff g e st2 = st3 at hst hsrc hdf rdead rtd rev
  refine ⟨fun x p hp => ?_, ?_, fun x hx => ?_, fun x hx => ?_, by
      show st3.src = st.src
      rw [hsrc]; exact q.src, by
      show DFr st.src st.ds st3.ds
      exact q.dfr.trans (by rw [← q.src]; exact hdf), L,
    (if st3.exc = true then none else g.teardown e (st3.effDeps e)).isSome, ?_, hq⟩
  · by_cases hxe : x = e
    · subst hxe
      simp only [fset_same] at hp
      split at hp
      · cases hp
      · exact hns.2 x _ p hp
    · simp only [fset_ne _ _ hxe] at hp
      rw [rtd] at hp
      exact tt x p hp
  · show st3.effStatus e = .clean
    rw [hst]; simp
  · show st3.effStatus x = .clean
    rw [hst]
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [fset_ne _ _ hxe]; exact q.clean x hx
  · show st3.dead x = true
    rw [rdead]; exact q.dead x hx
  · show st3.ev ++ _ = _
    rw [rev, hL]

/-- **RunEffect with the children it creates** (sec-runeffect, sec-createeffect, sec-handleerror):
  if the effect is not clean when it runs, its events are accepted by the once automaton and the
  invariant is kept. -/
theorem runEffect_ns (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) : ∀ (n e : Nat) (st : St V)
    (R : List Nat), g.nEff - e = n → e < g.nEff → InvR g st (e :: R) → TdNS st →
    (st.dead e = false → st.effStatus e ≠ .clean) →
    OStep st (runEffect g e st) ∧ TdNS (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st R hn he h ht hcl
  rw [runEffect_eq]
  split
  · exact ⟨OStep.refl st, ht⟩
  · rename_i hd
    have hde : st.dead e = false := by simpa using hd
    obtain ⟨b1, _, _, _⟩ := runBody_ok g hgr hrm e st he h hde
    obtain ⟨r1, r2, r3, r4, r7, r8, L, bb, r5, r6⟩ := runBody_ns g hgr hrm hns e R st h hde ht
    have o1 : OStep st (runBody g e st) := by
      refine ⟨r7, r8, fun r hr => ?_⟩
      have hre : r e = false := by
        cases hre : r e
        · rfl
        · rcases hr e hre with h' | h'
          · rw [hde] at h'; cases h'
          · exact absurd h' (hcl hde)
      refine ⟨L ++ [.run e bb], fset r e true, by rw [r5, List.append_assoc], ?_, fun x hx => ?_⟩
      · rw [onceRun_append, onceRun_quiet r L r6]
        simp [onceRun, onceStep, hre]
      · by_cases hxe : x = e
        · subst hxe; exact Or.inr r2
        · rw [fset_ne _ _ hxe] at hx
          rcases hr x hx with h' | h'
          · exact Or.inl (r4 x h')
          · exact Or.inr (r3 x h')
    generalize runBody g e st = st1 at b1 r1 o1
    split
    · obtain ⟨q, t⟩ := handleError_q g hrm e st1 r1
      exact ⟨o1.trans q.ostep, t⟩
    · have := foldl_induct (I := fun (a : St V) => InvR g a R ∧ TdNS a ∧ OStep st a)
        (f := fun a c => if a.exc = false ∧ a.dead e = false then createStep g (runEffect g c) c a else a)
        (children g e) st1 ⟨b1, r1, o1⟩ (by
          intro a c hc ha
          obtain ⟨hcn, hec, _⟩ := (mem_children g).mp hc
          obtain ⟨a1, a2, a3⟩ := ha
          split
          · unfold createStep
            split
            · have tf := fresh_tdns a c a2
              have of := fresh_ostep a c
              split
              · exact ⟨fresh_user_ok g c a a1 hcn, tf, a3.trans (of.trans (OStep.of_eq rfl rfl rfl rfl rfl))⟩
              · obtain ⟨q1, _⟩ := runEffect_ok g hgr hrm _ c (fresh c a) R rfl hcn (fresh_ok g c a a1 hcn)
                obtain ⟨o2, t2⟩ := ih (g.nEff - c) (by omega) c (fresh c a) R rfl hcn
                  (fresh_ok g c a a1 hcn) tf (fun _ => by simp [fresh])
                exact ⟨q1, t2, a3.trans (of.trans o2)⟩
            · exact ⟨a1, a2, a3⟩
          · exact ⟨a1, a2, a3⟩)
      exact ⟨this.2.2, this.2.1⟩

/-- Visiting an effect (step 2.e of sec-traverseeffecttree, step 1.d of sec-runusereffects): it
  runs only if IsDirty (sec-isdirty) finds it dirty, so not if it has run since it was last
  created. -/
theorem visit_ns (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) (e : Nat) (he : e < g.nEff)
    (R : List Nat) (st : St V) (h : InvR g st (excR g st (e :: R))) (ht : TdNS st) :
    OStep st (visit g st e) ∧ TdNS (visit g st e) := by
  by_cases hx : st.exc = true
  · have hv : visit g st e = st := by unfold visit; rw [ite_eq_left hx]
    rw [hv]; exact ⟨OStep.refl st, ht⟩
  unfold excR at h; rw [ite_eq_right hx] at h
  unfold visit; rw [ite_eq_right hx]
  split
  · obtain ⟨hg, hc, hs, hef, hout⟩ := h
    obtain ⟨p1, p2, p3, p4, p5, _, p7, p8, p9⟩ := isDirtyEff_ok g hgr hrm st e hg hc hef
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
    have hev : (isDirtyEff g st e).2.ev = st.ev := congrArg (fun x => x.2.2.2.2.2.2) hlf
    have htd : (isDirtyEff g st e).2.td = st.td := congrArg (fun x => x.2.2.2.2.1) hlf
    have hq : Quiet st (isDirtyEff g st e).2 := by
      refine ⟨fun x hx => ?_, fun x hx => by rw [St.life_dead hlf]; exact hx,
        ⟨[], by rw [hev]; simp, fun _ h => by simp at h⟩, p1, isDirtyEff_dfr g hgr hrm st e hg hc⟩
      by_cases hxe : x = e
      · subst hxe
        cases hb : (isDirtyEff g st x).1
        · exact p8 hb
        · exact absurd hx (p9 hb).2
      · rw [p7 x hxe]; exact hx
    have ht1 : TdNS (isDirtyEff g st e).2 := by
      intro x p hp
      rw [htd] at hp
      exact ht x p hp
    generalize isDirtyEff g st e = r at p1 p2 p3 p4 p5 p7 p8 p9 hs1 hi hlf hq ht1 hev htd
    obtain ⟨b, st'⟩ := r
    simp only at p9 hi hq ht1 ⊢
    cases b with
    | false => exact ⟨hq.ostep, ht1⟩
    | true =>
      obtain ⟨o, t⟩ := runEffect_ns g hgr hrm hns _ e st' R rfl he hi ht1
        (fun _ => by rw [(p9 rfl).1]; exact (p9 rfl).2)
      exact ⟨hq.ostep.trans o, t⟩
  · exact ⟨OStep.refl st, ht⟩

theorem foldl_visit_ns (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) (R : List Nat) :
    ∀ (l : List Nat) (st : St V), (∀ e ∈ l, e < g.nEff) → InvR g st (excR g st (l ++ R)) →
    TdNS st → OStep st (l.foldl (visit g) st) ∧ TdNS (l.foldl (visit g) st)
  | [], st, _, _, ht => ⟨OStep.refl st, ht⟩
  | e :: l, st, hl, h, ht => by
    simp only [List.foldl_cons]
    obtain ⟨o1, t1⟩ := visit_ns g hgr hrm hns e (hl e (by simp)) (l ++ R) st h ht
    obtain ⟨o2, t2⟩ := foldl_visit_ns hgr hrm hns R l _ (fun x hx => hl x (by simp [hx]))
      (visit_ok g hgr hrm e (hl e (by simp)) _ st h) t1
    exact ⟨o1.trans o2, t2⟩

/-- One step of a flush (step 5 of sec-processbatch: a traversal, and the end of the batch with
  RunUserEffects, sec-runusereffects). -/
theorem step_ns (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) (st : St V) (h : InvF g st)
    (ht : TdNS st) : OStep st (step g st) ∧ TdNS (step g st) := by
  have hR : InvR g st (excR g st (st.held ++ if st.mid = true then userList g else [])) := h
  have h0 : InvR g { st with sched := [], again := false }
      (excR g { st with sched := [], again := false } (travList g ++ userList g)) := by
    obtain ⟨a, b, c, d, e⟩ := hR
    refine InvR.toExc g ⟨a, b, fun x hx hl => ?_, d.of_eq' g rfl rfl rfl rfl rfl rfl rfl, e⟩
    have := c x hx hl
    exact ⟨this.1, Or.inr (mem_trav_user g this.1)⟩
  have hT : ∀ e ∈ travList g, e < g.nEff := fun e he => by
    simp [travList, List.mem_filter] at he; exact he.1
  obtain ⟨o1, t1⟩ := foldl_visit_ns g hgr hrm hns (userList g) (travList g) _ hT h0 ht
  have op : OStep st (pass g st) :=
    (OStep.of_eq (st' := { st with sched := [], again := false }) rfl rfl rfl rfl rfl).trans o1
  have tp : TdNS (pass g st) := t1
  have h1 := pass_ok g hgr hrm st hR
  unfold step
  dsimp only
  split
  · exact ⟨op, tp⟩
  · rename_i hx
    unfold excR at h1; rw [ite_eq_right hx] at h1
    split
    · exact ⟨op.trans (OStep.of_eq (st' := { pass g st with mid := true }) rfl rfl rfl rfl rfl), tp⟩
    · have h1' : InvR g { pass g st with prev := fun _ => none }
          (excR g { pass g st with prev := fun _ => none } (userRun g (pass g st) ++ [])) := by
        rw [List.append_nil]
        exact InvR.toExc g (h1.userRun.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      obtain ⟨o2, t2⟩ := foldl_visit_ns g hgr hrm hns [] _ _ (fun e he => mem_userRun g he) h1' tp
      unfold commit
      exact ⟨op.trans ((OStep.of_eq (st' := { pass g st with prev := fun _ => none }) rfl rfl rfl rfl rfl).trans
        (o2.trans (OStep.of_eq rfl rfl rfl rfl rfl))), t2⟩

/-- The teardowns held in a reachable state set no source. -/
theorem reach_tdns (hns : NoSets g) {st : St V} (hr : Reachable g st) : TdNS st := by
  intro e p hp
  obtain ⟨acc, hacc⟩ := (reachable_life g hr).2 e p hp
  exact hns.2 e acc p hacc

/-- Every flush from a reachable state (sec-flush, sec-flushbatch), whatever its outcome. -/
theorem flush_ostep (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) {st : St V}
    (hr : Reachable g st) (n : Nat) (st' : St V)
    (hf : flush g n st = .ok st' ∨ flush g n st = .depthExceeded st' ∨ flush g n st = .error st') :
    OStep st st' := by
  let P : St V → Prop := fun s => InvF g s ∧ TdNS s ∧ OStep st s
  have hstep : ∀ s, P s → P (step g s) := by
    intro s hs
    obtain ⟨o, t⟩ := step_ns g hgr hrm hns s hs.1 hs.2.1
    exact ⟨step_ok g hgr hrm s hs.1, t, hs.2.2.trans o⟩
  have h0 : P { st with flushing := true, tview := st.prev, mid := false, exc := false } :=
    ⟨InvF.start g (reachable_inv g hgr hrm hr), fun e p hp => reach_tdns g hns hr e p hp,
      OStep.of_eq rfl rfl rfl rfl rfl⟩
  unfold flush at hf
  generalize hl : flushLoop g n { st with flushing := true, tview := st.prev, mid := false, exc := false } = o at hf
  cases o with
  | ok s =>
    have := (flushLoop_ok_props g P hstep n _ s h0 rfl hl).1
    rcases hf with hf | hf | hf <;> cases hf
    exact this.2.2.trans (OStep.of_eq rfl rfl rfl rfl rfl)
  | depthExceeded s =>
    have := flushLoop_depth_props g P hstep n _ s h0 hl
    rcases hf with hf | hf | hf <;> cases hf
    exact this.2.2.trans (OStep.of_eq rfl rfl rfl rfl rfl)
  | error s =>
    have := flushLoop_error_props g P hstep n _ s h0 hl
    rcases hf with hf | hf | hf <;> cases hf
    exact this.2.2.trans (OStep.of_eq rfl rfl rfl rfl rfl)

/-- **Theorem (each effect runs at most once per flush, for every fixed effect tree of the base machine;
  reactivity.inv.termination).** Let the graph be acyclic, run the algorithms of the specification
  with [[Equals]] of the deriveds relating only identical values (`Graph.Std`), and let no effect
  function and no teardown set a source (`NoSets`; they may read, read inside `untrack`, and
  throw). Then for every flush from every reachable state, whether it completes, reaches the round
  limit or ends with an exception that no error boundary handles, the lifecycle events of the
  flush satisfy `OnceEvents`: between two runs of an effect the effect is created again, so each
  effect of the specification (an effect from its creation, sec-createeffect) runs at most once in
  the flush. This holds for every effect tree of the base machine (fixed by the graph: children
  do not depend on values, a block cannot choose its branch, the traversal enters every branch,
  and no function calls `flushSync()`, sec-annex-d-lean-simplifications): block, render, `pre`, branch and root effects that
  run when their parent creates them, `user` effects that their parent schedules, the children
  that a run destroys (DestroyEffectChildren, and the branch children that a block effect keeps,
  step 3 of sec-runeffect), error boundaries that destroy their content, and HandleError that
  destroys an effect whose first run threw. -/
theorem flush_runs_once (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) {st : St V}
    (hr : Reachable g st) (n : Nat) (st' : St V)
    (hf : flush g n st = .ok st' ∨ flush g n st = .depthExceeded st' ∨ flush g n st = .error st') :
    ∃ L, st'.ev = st.ev ++ L ∧ OnceEvents L := by
  obtain ⟨L, r', hL, ho, _⟩ := (flush_ostep g hgr hrm hns hr n st' hf).2.2 (fun _ => false) (fun _ h => by cases h)
  exact ⟨L, hL, onceRun_once L _ r' ho⟩

/-- **Corollary (the batch of a flush with no writes; reactivity.inv.batching).** "All writes made
  between two flushes form one batch, whose affected effects run once, after the batch is flushed,
  and see the final values." For a flush from a reachable state in which no effect function and no
  teardown sets a source (`NoSets`) and that completes: the sources keep the values that the
  writes of the batch left (`st'.src = st.src`); each effect runs at most once in the flush
  (`OnceEvents`, `flush_runs_once`); and every effect that is live after the flush and that
  Theorem H' (`no_lost_updates`) covers recorded in its last run, for every signal, the meaning of
  the signal for those values (`trueVal g st.src`). So every effect that the flush ran read the
  final values of the batch. -/
theorem flush_batch_once_final (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) {st st' : St V}
    (hr : Reachable g st) (n : Nat) (hf : flush g n st = .ok st') :
    st'.src = st.src ∧ (∃ L, st'.ev = st.ev ++ L ∧ OnceEvents L) ∧
    ∀ e, e < g.nEff → st'.live e = true → e ∉ st'.held → (st'.susp e = false ∨ st'.effDeps e ≠ []) →
      e ∉ st'.failed → st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st.src d.sig := by
  have hsrc : st'.src = st.src := (flush_ostep g hgr hrm hns hr n st' (Or.inl hf)).1
  refine ⟨hsrc, flush_runs_once g hgr hrm hns hr n st' (Or.inl hf), fun e he hl hh hs hfl => ?_⟩
  obtain ⟨hc, _, hd, _⟩ := no_lost_updates hgr hrm hr n hf e he hl hh hs hfl
  exact ⟨hc, fun d hdm => by rw [← hsrc]; exact (hd d hdm).2.1⟩

/-- **Theorem (each derived is evaluated at most once per flush when no effect writes;
  reactivity.derived.glitch-free, reactivity.derived.memo).** Under the hypotheses of
  `flush_runs_once`, for every flush from a reachable state, whatever its outcome, the function of
  each derived runs at most once in UpdateDerived (the instrumentation `DSt.runs` grows by at most
  one; a teardown that reads a derived gets `trueVal` without an evaluation, while step 3.c of
  sec-teardownvalue evaluates the function, so those evaluations are not counted), and a
  derived whose function ran is up to date at the end of the flush (`OK`: it has a value and every
  dependency it recorded has its recorded version). This holds whatever the number of paths from a
  changed source to the derived and the number of effects that read it, and also when the flush
  destroys the last effect that reads a derived, which disconnects it (steps 2.a, 2.c and 2.e of
  sec-removereaction), and a later effect of the flush reads it again: the derived is then
  `maybe-dirty` and IsDirty (sec-isdirty) finds its dependencies unchanged. -/
theorem flush_derived_once (hgr : g.Acyclic) (hrm : g.Std) (hns : NoSets g) {st : St V}
    (hr : Reachable g st) (n : Nat) (st' : St V)
    (hf : flush g n st = .ok st' ∨ flush g n st = .depthExceeded st' ∨ flush g n st = .error st') (k : Nat) :
    st.ds.runs k ≤ st'.ds.runs k ∧ st'.ds.runs k ≤ st.ds.runs k + 1 ∧
      (st'.ds.runs k ≠ st.ds.runs k → OK st'.src st'.ds k) := by
  have h := flush_ostep g hgr hrm hns hr n st' hf
  rw [h.1]
  exact h.2.1.runs k

end

end SvelteReactivity.Once
