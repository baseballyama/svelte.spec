/-
  Annex D.1, the effects of the extended machine and of the base machine at the end of each flush
  (sec-annex-d-lean-machine-sim): the side of the base machine.

  For a graph of the base machine whose effects are top-level effects (`Graph.Flat`), whose
  functions only read signals outside `untrack` (`BRO`) and return no teardown, a flush that
  completes changes no source and destroys, pauses and suspends no effect, and no run throws, so
  that no effect is left in `failed` or `held`. These are the side conditions of Theorem H'
  (`no_lost_updates`) that `MachineSim.lean` needs.

  Clause references: sec-runeffect, sec-updatereaction, sec-processbatch, sec-flushbatch, sec-flush,
  sec-traverseeffecttree, sec-runusereffects, sec-destroyeffect.
-/
import SvelteReactivity.RoundProofs
import SvelteReactivity.Theorems

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XSim

open SvelteReactivity

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- A function of an effect of the base machine that only reads signals outside `untrack`
  (sec-get): no write, no untracked read, no exception. -/
def BRO : Eff V → Prop
  | .done => True
  | .read _ k => ∀ v, BRO (k v)
  | _ => False

/-- The fragment of the base machine: top-level effects (`Graph.Flat`) whose functions only read
  and return no teardown (step 8.a of sec-runeffect, req reactivity.effect.non-function-return),
  and that are neither root nor branch effects. Root and branch effects run with ActiveReaction
  null (step 3 of sec-updatereaction), so their reads are not dependencies; the base machine
  records them (Annex D.1, sec-annex-d-lean-model), and the extended machine has no branch
  effects, so the fragment leaves them out. -/
structure BFrag (g : Graph V) : Prop where
  flat : g.Flat
  ro : ∀ e, BRO (g.eff e)
  td : ∀ e acc, g.teardown e acc = none
  kind : ∀ e, g.kind e ≠ .root ∧ g.kind e ≠ .branch

/-- What the steps of a flush of the fragment keep: the sources, which effects exist, are inert or
  suspended, whether an exception propagates, and that no effect holds a teardown or has a run that
  threw. (sec-flush, sec-flushbatch, sec-runeffect) -/
structure BP (a b : St V) : Prop where
  src : b.src = a.src
  dead : b.dead = a.dead
  inert : b.inert = a.inert
  susp : b.susp = a.susp
  exc : b.exc = a.exc
  td : (∀ e, a.td e = none) → ∀ e, b.td e = none
  failed : a.failed = [] → b.failed = []

theorem BP.refl (a : St V) : BP a a := ⟨rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => h⟩

theorem BP.trans {a b c : St V} (h1 : BP a b) (h2 : BP b c) : BP a c :=
  ⟨h2.src.trans h1.src, h2.dead.trans h1.dead, h2.inert.trans h1.inert, h2.susp.trans h1.susp,
   h2.exc.trans h1.exc, fun h => h2.td (h1.td h), fun h => h2.failed (h1.failed h)⟩

/-- A step that changes none of the fields of `BP`. -/
theorem BP.same {a b : St V} (h1 : b.src = a.src) (h2 : b.dead = a.dead) (h3 : b.inert = a.inert)
    (h4 : b.susp = a.susp) (h5 : b.exc = a.exc) (h6 : b.td = a.td) (h7 : b.failed = a.failed) : BP a b :=
  ⟨h1, h2, h3, h4, h5, fun h e => by rw [h6]; exact h e, fun h => by rw [h7]; exact h⟩

section
variable (g : Graph V)

theorem execEff_ro (e : Nat) : ∀ (p : Eff V), BRO p → ∀ (acc : List (Dep V)) (ws : List Nat) (st : St V),
    ∃ ds, (execEff g e p acc ws st).1 = { st with ds := ds }
  | .done, _, acc, ws, st => ⟨st.ds, rfl⟩
  | .read s k, h, acc, ws, st => by
    simp only [execEff]
    obtain ⟨ds, hds⟩ := execEff_ro e _ (h _) (record acc s (curVer st.src (getEff g st.src [sigs acc ++ [s]] s st.ds).1 s)
      (getEff g st.src [sigs acc ++ [s]] s st.ds).2) ws { st with ds := (getEff g st.src [sigs acc ++ [s]] s st.ds).1 }
    exact ⟨ds, hds⟩
  | .write _ _ _, h, _, _, _ => absurd h id
  | .readU _ _, h, _, _, _ => absurd h id
  | .throw, h, _, _, _ => absurd h id

theorem scheduleEffect_bp (st : St V) (e : Nat) (s : Status) : BP st (scheduleEffect st e s) :=
  BP.same rfl rfl rfl rfl rfl rfl rfl

theorem siStep_bp (e : Nat) (st : St V) (i : Nat) : BP st (siStep e st i) := by
  unfold siStep
  split
  · exact scheduleEffect_bp st e _
  · split
    · exact scheduleEffect_bp st e _
    · exact BP.refl st

theorem selfInval_bp (e : Nat) : ∀ (ws : List Nat) (st : St V), BP st (selfInval e ws st)
  | [], st => BP.refl st
  | i :: ws, st => by
    unfold selfInval
    simp only [List.foldl_cons]
    exact (siStep_bp e st i).trans (selfInval_bp e ws _)

theorem selfInvalIf_bp (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    BP st (selfInvalIf e acc ws st) := by
  unfold selfInvalIf; split
  · exact selfInval_bp e ws st
  · exact BP.refl st

theorem recheck_bp (e : Nat) (st : St V) : BP st (recheck e st) := by
  unfold recheck; split
  · exact scheduleEffect_bp st e _
  · exact BP.refl st

theorem runEff_bp (hF : BFrag g) (e : Nat) (st : St V) (hx : st.exc = false) : BP st (runEff g e st) := by
  obtain ⟨ds, hds⟩ := execEff_ro g e (g.eff e) (hF.ro e) [] [] (runStart e st)
  unfold runEff
  dsimp only
  rw [hds]
  rw [ite_eq_right (show ¬ ({ runStart e st with ds := ds } : St V).exc = true by show ¬ st.exc = true; simp [hx])]
  have h1 : BP st (commitEff g e (execEff g e (g.eff e) [] [] (runStart e st)).2.1 { runStart e st with ds := ds }) :=
    BP.same rfl rfl rfl rfl rfl rfl rfl
  refine ((h1.trans (selfInvalIf_bp e _ _ _)).trans (recheck_bp e _)).trans ⟨rfl, rfl, rfl, rfl, rfl, fun h => h, fun h => ?_⟩
  simp [h]

/-- The states of a flush of the fragment: no exception propagates and no effect holds a teardown. (sec-flushbatch, sec-runeffect) -/
def BOK (st : St V) : Prop := st.exc = false ∧ ∀ e, st.td e = none

theorem BP.ok {a b : St V} (h : BP a b) (ha : BOK a) : BOK b := ⟨h.exc.trans ha.1, h.td ha.2⟩

theorem runBody_bp (hF : BFrag g) (e : Nat) (st : St V) (h : BOK st) : BP st (runBody g e st) := by
  unfold runBody
  rw [destroyKids_flat g hF.flat]
  have h2 : runTeardown g false e st = st := by unfold runTeardown; rw [h.2 e]
  dsimp only
  rw [h2]
  have h3 := runEff_bp g hF e st h.1
  refine h3.trans ⟨rfl, rfl, rfl, rfl, rfl, fun ht x => ?_, fun hf => hf⟩
  simp only [fset_apply]
  split
  · split
    · rfl
    · exact hF.td e _
  · exact ht x

theorem runEffect_bp (hF : BFrag g) (e : Nat) (st : St V) (h : BOK st) : BP st (runEffect g e st) := by
  rw [runEffect_flat g hF.flat]
  split
  · exact BP.refl st
  · have hb := runBody_bp g hF e st h
    rw [ite_eq_right (by rw [hb.exc, h.1]; simp)]
    exact hb

theorem isDirtyEff_bp (st : St V) (e : Nat) : BP st (isDirtyEff g st e).2 := by
  unfold isDirtyEff
  split
  · exact BP.refl st
  · exact BP.refl st
  · split
    · exact BP.refl st
    · dsimp only
      split
      · exact BP.same rfl rfl rfl rfl rfl rfl rfl
      · exact BP.same rfl rfl rfl rfl rfl rfl rfl

theorem visit_bp (hF : BFrag g) (st : St V) (e : Nat) (h : BOK st) : BP st (visit g st e) := by
  unfold visit
  split
  · exact BP.refl st
  · split
    · have hd := isDirtyEff_bp g st e
      dsimp only
      split
      · exact hd.trans (runEffect_bp g hF e _ (hd.ok h))
      · exact hd
    · exact BP.refl st

theorem foldl_visit_bp (hF : BFrag g) : ∀ (l : List Nat) (st : St V), BOK st → BP st (l.foldl (visit g) st)
  | [], st, _ => BP.refl st
  | e :: l, st, h => by
    simp only [List.foldl_cons]
    have h1 := visit_bp g hF st e h
    exact h1.trans (foldl_visit_bp hF l _ (h1.ok h))

theorem step_bp (hF : BFrag g) (st : St V) (h : BOK st) : BP st (step g st) := by
  have h0 : BP st ({ st with sched := [], again := false } : St V) := BP.same rfl rfl rfl rfl rfl rfl rfl
  have hp : BP st (pass g st) := h0.trans (foldl_visit_bp g hF _ _ (h0.ok h))
  unfold step
  dsimp only
  split
  · exact hp
  · split
    · exact hp.trans (BP.same rfl rfl rfl rfl rfl rfl rfl)
    · unfold commit
      have h1 : BP st ({ pass g st with prev := fun _ => none } : St V) := hp.trans (BP.same rfl rfl rfl rfl rfl rfl rfl)
      have h2 := h1.trans (foldl_visit_bp g hF (userRun g (pass g st)) _ (h1.ok h))
      exact h2.trans (BP.same rfl rfl rfl rfl rfl rfl rfl)

theorem flushLoop_bp (hF : BFrag g) : ∀ (n : Nat) (st st' : St V), BOK st → flushLoop g n st = .ok st' → BP st st'
  | 0, st, st', _, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf; exact BP.refl st
    · cases hf
  | n + 1, st, st', h, hf => by
    unfold flushLoop at hf
    split at hf
    · cases hf; exact BP.refl st
    · have hs := step_bp g hF st h
      dsimp only at hf
      split at hf
      · cases hf
      · exact hs.trans (flushLoop_bp hF n _ st' (hs.ok h) hf)

/-- **A flush of the fragment that completes** changes no source, destroys, pauses and suspends no
  effect, leaves no exception propagating, and no effect holds a teardown or is in `failed`
  (sec-flush, sec-flushbatch). -/
theorem flush_bp (hF : BFrag g) (n : Nat) (st st' : St V) (h : BOK st) (hf : flush g n st = .ok st') :
    BP st st' := by
  unfold flush at hf
  have h0 : BP st ({ st with flushing := true, tview := st.prev, mid := false, exc := false } : St V) :=
    BP.same rfl rfl rfl rfl h.1.symm rfl rfl
  split at hf
  · rename_i st'' hl
    cases hf
    exact (h0.trans (flushLoop_bp g hF n _ st'' (h0.ok h) hl)).trans (BP.same rfl rfl rfl rfl rfl rfl rfl)
  · cases hf
  · cases hf

end

end SvelteReactivity.XSim
