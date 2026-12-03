/-
  Annex D.1, the runs of a flush on the fragment of sec-annex-d-lean-machine-sim.

  `sim_flush` relates what the effects observe when a flush ends. This file relates the runs of a
  flush themselves, from every pair of states of `JReach`: in the base machine, a flush that
  completes runs only effects that are live when it starts, each at most once, and in the extended
  machine `flushSync()` starts at most one run of each effect. So an effect that was destroyed
  (in either machine) does not run in a later flush (req reactivity.effect.destroyed-not-run),
  and no effect runs twice in a flush (req reactivity.derived.glitch-free for effects: an effect
  never observes an intermediate state of a flush).

  Clause references: sec-flush, sec-flushbatch, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-runeffect, sec-updatereaction, sec-destroyeffect,
  sec-annex-d-lean-machine-sim.
-/
import SvelteReactivity.MachineSim
import SvelteReactivity.MachineUnifyOnce

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XSim

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-- The runs that the base machine records (`log`, one entry per run of RunEffect, step 6 of
  sec-runeffect) between two states are runs of effects that are live in the first: a destroyed or
  inert effect is skipped by the traversal and by RunUserEffects (step 2.b of
  sec-traverseeffecttree, step 1.a of sec-runusereffects). -/
def BRuns (a b : St V) : Prop := ∃ L, b.log = a.log ++ L ∧ ∀ e ∈ L, a.live e = true

theorem BRuns.refl (a : St V) : BRuns a a := ⟨[], by simp, by simp⟩

theorem BRuns.same {a b : St V} (h : b.log = a.log) : BRuns a b := ⟨[], by simp [h], by simp⟩

theorem BRuns.trans {a b c : St V} (h1 : BRuns a b) (h2 : BRuns b c) (hp : BP a b) : BRuns a c := by
  obtain ⟨L1, e1, l1⟩ := h1
  obtain ⟨L2, e2, l2⟩ := h2
  refine ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact l1 e h
  · have := l2 e h
    simp only [St.live, hp.dead, hp.inert] at this
    exact this

theorem siStep_log (e : Nat) (st : St V) (i : Nat) : (siStep e st i).log = st.log := by
  unfold siStep; split
  · rfl
  · split <;> rfl

theorem selfInval_log (e : Nat) : ∀ (ws : List Nat) (st : St V), (selfInval e ws st).log = st.log
  | [], _ => rfl
  | i :: ws, st => by
    unfold selfInval
    simp only [List.foldl_cons]
    exact (selfInval_log e ws _).trans (siStep_log e st i)

theorem selfInvalIf_log (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (selfInvalIf e acc ws st).log = st.log := by
  unfold selfInvalIf; split
  · exact selfInval_log e ws st
  · rfl

theorem recheck_log (e : Nat) (st : St V) : (recheck e st).log = st.log := by
  unfold recheck; split <;> rfl

/-- A run of an effect of the fragment records exactly one run, of that effect (step 6 of
  sec-runeffect). -/
theorem runEff_log (hF : BFrag g) (e : Nat) (st : St V) (hx : st.exc = false) :
    (runEff g e st).log = st.log ++ [e] := by
  obtain ⟨ds, hds⟩ := execEff_ro g e (g.eff e) (hF.ro e) [] [] (runStart e st)
  unfold runEff
  dsimp only
  rw [hds]
  rw [ite_eq_right (show ¬ ({ runStart e st with ds := ds } : St V).exc = true by show ¬ st.exc = true; simp [hx])]
  show (recheck e (selfInvalIf e _ _ (commitEff g e _ { runStart e st with ds := ds }))).log ++ [e] = _
  rw [recheck_log, selfInvalIf_log]
  rfl

theorem runBody_log (hF : BFrag g) (e : Nat) (st : St V) (h : BOK st) :
    (runBody g e st).log = st.log ++ [e] := by
  unfold runBody
  rw [destroyKids_flat g hF.flat]
  have h2 : runTeardown g false e st = st := by unfold runTeardown; rw [h.2 e]
  dsimp only
  rw [h2]
  exact runEff_log g hF e st h.1

theorem isDirtyEff_log (st : St V) (e : Nat) : (isDirtyEff g st e).2.log = st.log := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

/-- Visiting an effect runs at most that effect, and only if it is live
  (sec-traverseeffecttree, sec-runusereffects). -/
theorem visit_runs (hF : BFrag g) (st : St V) (e : Nat) (h : BOK st) : BRuns st (visit g st e) := by
  unfold visit
  split
  · exact BRuns.refl st
  · split
    · rename_i hl
      have hd := isDirtyEff_bp g st e
      have hdl := isDirtyEff_log g st e
      dsimp only
      split
      · rw [runEffect_flat g hF.flat]
        split
        · exact BRuns.same hdl
        · have hb := runBody_bp g hF e _ (hd.ok h)
          rw [ite_eq_right (by rw [hb.exc, (hd.ok h).1]; simp)]
          refine ⟨[e], by rw [runBody_log g hF e _ (hd.ok h), hdl], fun x hx => ?_⟩
          rw [List.mem_singleton.mp hx]
          exact hl
      · exact BRuns.same hdl
    · exact BRuns.refl st

theorem foldl_visit_runs (hF : BFrag g) : ∀ (l : List Nat) (st : St V), BOK st → BRuns st (l.foldl (visit g) st)
  | [], st, _ => BRuns.refl st
  | e :: l, st, h => by
    simp only [List.foldl_cons]
    have h1 := visit_bp g hF st e h
    exact (visit_runs g hF st e h).trans (foldl_visit_runs hF l _ (h1.ok h)) h1

theorem step_runs (hF : BFrag g) (st : St V) (h : BOK st) : BRuns st (step g st) := by
  have h0 : BP st ({ st with sched := [], again := false } : St V) := BP.same rfl rfl rfl rfl rfl rfl rfl
  have hp : BP st (pass g st) := h0.trans (foldl_visit_bp g hF _ _ (h0.ok h))
  have hr : BRuns st (pass g st) := by
    obtain ⟨L, e1, l1⟩ := foldl_visit_runs g hF (travList g) ({ st with sched := [], again := false } : St V) (h0.ok h)
    exact ⟨L, e1, fun e he => l1 e he⟩
  unfold step
  dsimp only
  split
  · exact hr
  · split
    · obtain ⟨L, e1, l1⟩ := hr
      exact ⟨L, e1, l1⟩
    · unfold commit
      have h1 : BP st ({ pass g st with prev := fun _ => none } : St V) := hp.trans (BP.same rfl rfl rfl rfl rfl rfl rfl)
      have r1 : BRuns st ({ pass g st with prev := fun _ => none } : St V) := by
        obtain ⟨L, e1, l1⟩ := hr
        exact ⟨L, e1, l1⟩
      obtain ⟨L, e2, l2⟩ := r1.trans (foldl_visit_runs g hF (userRun g (pass g st)) _ (h1.ok h)) h1
      exact ⟨L, e2, l2⟩

theorem flushLoop_runs (hF : BFrag g) : ∀ (n : Nat) (st st' : St V), BOK st → flushLoop g n st = .ok st' → BRuns st st'
  | 0, st, st', _, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf; exact BRuns.refl st
    · cases hf
  | n + 1, st, st', h, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf; exact BRuns.refl st
    · have hs := step_bp g hF st h
      dsimp only at hf
      split at hf
      · cases hf
      · exact (step_runs g hF st h).trans (flushLoop_runs hF n _ st' (hs.ok h) hf) hs

/-- **A flush of the fragment that completes runs only effects that are live when it starts**
  (sec-flush, sec-traverseeffecttree, sec-runusereffects, req reactivity.effect.destroyed-not-run). -/
theorem flush_runs (hF : BFrag g) (n : Nat) (st st' : St V) (h : BOK st) (hf : flush g n st = .ok st') :
    BRuns st st' := by
  unfold flush at hf
  have h0 : BP st ({ st with flushing := true, tview := st.prev, mid := false, exc := false } : St V) :=
    BP.same rfl rfl rfl rfl h.1.symm rfl rfl
  split at hf
  · rename_i st'' hl
    cases hf
    obtain ⟨L, e1, l1⟩ := flushLoop_runs g hF n _ st'' (h0.ok h) hl
    exact ⟨L, e1, l1⟩
  · cases hf
  · cases hf

theorem flushLoop_zero (n : Nat) (s s' : St V) (h : flushLoop g 0 s = .ok s') : flushLoop g (n + 1) s = .ok s' := by
  rw [flushLoop.eq_1] at h
  rw [flushLoop.eq_2]
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    exact h
  · cases h

/-- A flush with round limit 0 that completes completes with any round limit, with the same state
  (sec-flush: it had nothing to do). -/
theorem flush_zero (n : Nat) (st st' : St V) (hf : flush g 0 st = .ok st') : flush g (n + 1) st = .ok st' := by
  unfold flush at hf ⊢
  split at hf
  · rename_i st'' hl
    rw [flushLoop_zero g n _ _ hl]
    exact hf
  · cases hf
  · cases hf

theorem bro_noWrite : ∀ (p : Eff V), BRO p → p.NoWrite
  | .done, _ => trivial
  | .read _ k, h => fun v => bro_noWrite (k v) (h v)
  | .write _ _ _, h => absurd h id
  | .readU _ _, h => absurd h id
  | .throw, h => absurd h id

end

/-! ### The runs of a flush in both machines -/

section
variable {bg : Graph V} {se : V → V → Bool} {stale : R} {ie : R → Bool} {limit : Nat}

/-- **The runs of `flushSync()` in both machines** (sec-flush, sec-processbatch,
  sec-traverseeffecttree, sec-runusereffects, sec-destroyeffect; req
  reactivity.effect.destroyed-not-run, req reactivity.derived.glitch-free,
  req reactivity.inv.termination). From every pair of states that the two machines reach by the
  same operations (`JReach`), when `flushSync()` completes in the base machine, the runs it
  records are each of a different effect, and each of an effect that is live before and after
  the flush; an effect that was created and destroyed in the extended machine is not among them.
  In the extended machine, `flushSync()` starts at most one run of each effect. -/
theorem sim_flush_runs (hbg : bg.Acyclic) (hstd : bg.Std) (hF : BFrag bg) {b b' : St V} {x : MS V X R}
    (hj : JReach bg se stale ie limit b x) (n fuel : Nat) (hbf : flush bg n b = .ok b') :
    (∃ L, b'.log = b.log ++ L ∧ L.Nodup ∧
      ∀ e ∈ L, b.live e = true ∧ b'.live e = true ∧ (e < x.next → x.live e = true)) ∧
    ∃ l, ((TopOp.flush fuel).run (ofBaseM bg se stale ie limit) x).ev = x.ev ++ l ∧ ∀ e, starts e l ≤ 1 := by
  have hi := jreach_inv bg se stale ie limit hbg hF hj
  have hbp := flush_bp bg hF n b b' hi.ok hbf
  obtain ⟨L, hL, hlive⟩ := flush_runs bg hF n b b' hi.ok hbf
  refine ⟨⟨L, hL, ?_, fun e he => ⟨hlive e he, ?_, fun hn => ?_⟩⟩, ?_⟩
  · -- Theorem D': each effect runs at most once in a flush without writes
    have hm : ∃ m, flush bg (m + 1) b = .ok b' := by
      cases n with
      | zero => exact ⟨0, flush_zero bg 0 b b' hbf⟩
      | succ m => exact ⟨m, hbf⟩
    obtain ⟨m, hm⟩ := hm
    obtain ⟨st', hst', L1, L2, h1, h2, hlog⟩ :=
      flush_terminates_no_writes hbg hstd hF.flat (fun e => bro_noWrite (bg.eff e) (hF.ro e))
        (fun e acc p hp => by rw [hF.td e acc] at hp; cases hp) hj.base m
    rw [hm] at hst'
    cases hst'
    have hLe : L = L1 ++ L2 := by
      rw [hL, List.append_assoc] at hlog
      exact List.append_cancel_left hlog
    rw [hLe]
    have n1 : (travList bg).Nodup := (List.nodup_range).filter _
    have n2 : (userList bg).Nodup := (List.nodup_range).filter _
    refine List.nodup_append.mpr ⟨h1.nodup n1, h2.nodup n2, fun a ha c hc hac => ?_⟩
    have ka := (List.mem_filter.mp (h1.subset ha)).2
    have kc := (List.mem_filter.mp (h2.subset hc)).2
    subst hac
    simp only [decide_eq_true_eq] at ka kc
    exact ka kc
  · have := hlive e he
    simp only [St.live, hbp.dead, hbp.inert] at this ⊢
    exact this
  · rw [hi.live e, hlive e he]
    simp [hn]
  · have hg : (ofBaseM bg se stale ie limit : MG V X R).x.Acyclic := ofBase_acyclic hbg se stale ie
    have hXF := ofBaseM_frag (X := X) hF se stale ie limit
    have hN : NoWrites (ofBaseM bg se stale ie limit : MG V X R) :=
      ⟨fun t => ro_noWrite _ (hXF.ro t), hXF.listenE, hXF.listenD⟩
    exact flushSync_once (ofBaseM bg se stale ie limit) hN hg (JReach.ext bg se stale ie limit hj).mreach fuel

end

end SvelteReactivity.XSim
