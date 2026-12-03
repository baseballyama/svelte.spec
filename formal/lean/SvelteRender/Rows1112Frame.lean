/-
  Annex D.6 (SvelteRender), bindings and events on the reactivity machine (chapters 11 and 12):
  a property of the sources and of the recorded dependencies of one effect that only runs of
  effects can break.

  `StateExtReach.lean` (Annex D.1) carries a property of the values of the sources through every
  operation of the machine (`SrcOk`). The binding models of `Rows1112Bind.lean` need a property
  that also reads the [[Deps]] of the binding effect (sec-commitdependencies) and the [[Version]]
  of the sources (sec-newversion): `DOk P x st` says that `P` holds of the sources and of the
  dependencies of the effect `x`, and that no effect has a teardown. When every run of an effect
  keeps `P` (`hR`) and `P` is kept when the dependencies are emptied (a new effect,
  sec-createeffect), `P` holds after every operation of the machine: a flush (completed, stopped by
  the round limit, or ended by an exception, sec-flush), the creation and destruction of top-level
  effects (sec-createeffect, sec-destroyeffect), pausing and resumption (sec-pauseeffect,
  sec-resumeeffect), and the suspension and resumption of owned effects
  (sec-suspendownedeffects, sec-resumeownedeffects). These are lemmas: they formalize nothing by
  themselves.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112.
-/
import SvelteReactivity.StateExtReach

namespace SvelteRender.Rows1112

open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section frame
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- `P` holds of the sources ([[Value]] and [[Version]], sec-reactivity-sources) and of the
    [[Deps]] of the effect `x` (sec-commitdependencies), and no effect has a teardown
    (sec-runteardown). -/
structure DOk (P : Src V → List (Dep V) → Prop) (x : Nat) (st : St V) : Prop where
  p : P st.src (st.effDeps x)
  td : ∀ e, st.td e = none

theorem DOk.congr {P : Src V → List (Dep V) → Prop} {x : Nat} {st st' : St V} (h : DOk P x st)
    (hs : st'.src = st.src) (hd : st'.effDeps x = st.effDeps x) (ht : st'.td = st.td) :
    DOk P x st' :=
  ⟨by rw [hs, hd]; exact h.p, fun e => by rw [ht]; exact h.td e⟩

variable {P : Src V → List (Dep V) → Prop} {x : Nat}
  (hT : ∀ e deps, g.teardown e deps = none)
  (hP0 : ∀ σ deps, P σ deps → P σ [])
  (hR : ∀ e st, DOk P x st → P (runEff g e st).src ((runEff g e st).effDeps x))
include hT hP0 hR

theorem dok_runEff (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (runEff g e st) :=
  ⟨hR e st h, fun y => by rw [StateExt.runEff_td]; exact h.td y⟩

omit hP0 hR in
theorem runTeardown_none' (d : Bool) (e : Nat) (st : St V) (h : st.td e = none) :
    runTeardown g d e st = st := by
  unfold runTeardown; rw [h]

omit hP0 hR in
theorem dok_destroyTail (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (destroyTail g e st) := by
  unfold destroyTail runTeardown
  dsimp only
  rw [h.td e]
  exact h.congr rfl rfl rfl

omit hP0 hR in
theorem dok_destroy : ∀ (n e : Nat) (st : St V), g.nEff - e = n → DOk P x st →
    DOk P x (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [destroy_eq]
  refine dok_destroyTail g hT e _ ?_
  unfold destroyKids
  exact foldl_induct (I := DOk P x) _ _ h (by
    intro b c hc hb
    dsimp only
    split
    · have := ((mem_children g).mp hc)
      exact ih (g.nEff - c) (by omega) c b rfl hb
    · exact hb)

omit hP0 hR in
theorem dok_destroyKids (Q : Nat → Bool) (e : Nat) (st : St V) (h : DOk P x st) :
    DOk P x (destroyKids g Q e st) := by
  unfold destroyKids
  exact foldl_induct (I := DOk P x) _ _ h (by
    intro b c _ hb
    split
    · exact dok_destroy g hT _ c b rfl hb
    · exact hb)

omit hT hR in
theorem dok_fresh (c : Nat) (st : St V) (h : DOk P x st) : DOk P x (fresh c st) := by
  refine ⟨?_, fun y => ?_⟩
  · simp only [fresh]
    by_cases hc : x = c
    · subst hc; simp only [fset_same]; exact hP0 _ _ h.p
    · rw [fset_ne _ _ hc]; exact h.p
  · simp only [fresh]
    by_cases hy : y = c
    · subst hy; simp
    · rw [fset_ne _ _ hy]; exact h.td y

theorem dok_runBody (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (runBody g e st) := by
  unfold runBody
  dsimp only
  have h1 := dok_destroyKids g hT (destroyable g e) e st h
  rw [runTeardown_none' g hT false e _ (h1.td e)]
  have h3 := dok_runEff g hT hP0 hR e _ h1
  refine ⟨h3.p, fun y => ?_⟩
  simp only
  by_cases hy : y = e
  · subst hy; simp only [fset_same]; split
    · rfl
    · exact hT _ _
  · rw [fset_ne _ _ hy]; exact h3.td y

omit hP0 hR in
theorem dok_boundaryUp : ∀ (a : Nat) (st : St V), DOk P x st → DOk P x (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st h
  unfold boundaryUp
  split
  · split
    · exact dok_destroyKids g hT _ a _ (h.congr rfl rfl rfl)
    · exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · exact ih _ (by assumption) st h
      · exact h

omit hP0 hR in
theorem dok_invokeBoundary (a : Nat) (st : St V) (h : DOk P x st) :
    DOk P x (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact h.congr rfl rfl rfl
  · exact dok_boundaryUp g hT a st h

omit hP0 hR in
theorem dok_handleError (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (handleError g e st) := by
  unfold handleError
  split
  · have d := dok_destroy g hT _ e { st with exc := false } rfl (h.congr rfl rfl rfl)
    dsimp only
    split
    · exact d.congr rfl rfl rfl
    · exact dok_invokeBoundary g hT _ _ (d.congr rfl rfl rfl)
  · exact dok_invokeBoundary g hT e st h

theorem dok_runEffect : ∀ (n e : Nat) (st : St V), g.nEff - e = n → DOk P x st →
    DOk P x (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [runEffect_eq]
  split
  · exact h
  · have b := dok_runBody g hT hP0 hR e st h
    split
    · exact dok_handleError g hT e _ b
    · exact foldl_induct (I := DOk P x) _ _ b (by
        intro a c hc ha
        obtain ⟨hcn, hec, _⟩ := (mem_children g).mp hc
        split
        · unfold createStep
          split
          · split
            · exact (dok_fresh hP0 c a ha).congr rfl rfl rfl
            · exact ih (g.nEff - c) (by omega) c _ rfl (dok_fresh hP0 c a ha)
          · exact ha
        · exact ha)

omit hT hP0 hR in
theorem isDirtyEff_effDeps (st : St V) (e : Nat) : (isDirtyEff g st e).2.effDeps = st.effDeps := by
  unfold isDirtyEff
  split
  · rfl
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

theorem dok_visit (st : St V) (e : Nat) (h : DOk P x st) : DOk P x (visit g st e) := by
  unfold visit
  split
  · exact h
  · split
    · have h1 : DOk P x (isDirtyEff g st e).2 :=
        h.congr (StateExt.isDirtyEff_src g st e) (by rw [isDirtyEff_effDeps])
          (StateExt.isDirtyEff_td g st e)
      dsimp only
      split
      · exact dok_runEffect g hT hP0 hR _ e _ rfl h1
      · exact h1
    · exact h

theorem dok_visits (l : List Nat) (st : St V) (h : DOk P x st) : DOk P x (l.foldl (visit g) st) :=
  foldl_induct (I := DOk P x) _ _ h (fun b e _ hb => dok_visit g hT hP0 hR b e hb)

theorem dok_step (st : St V) (h : DOk P x st) : DOk P x (step g st) := by
  unfold step
  have h1 : DOk P x (pass g st) := dok_visits g hT hP0 hR _ _ (h.congr rfl rfl rfl)
  dsimp only
  split
  · exact h1
  · split
    · exact h1.congr rfl rfl rfl
    · unfold commit
      dsimp only
      exact (dok_visits g hT hP0 hR (userRun g (pass g st)) { pass g st with prev := fun _ => none }
        (h1.congr rfl rfl rfl)).congr rfl rfl rfl

theorem dok_flushOk (n : Nat) (st st' : St V) (h : DOk P x st) (hf : flush g n st = .ok st') :
    DOk P x st' :=
  (flush_ok_props g (DOk P x) (dok_step g hT hP0 hR) (fun s _ _ _ hs => hs.congr rfl rfl rfl) n st st'
    (h.congr rfl rfl rfl) hf).1

theorem dok_flushDepth (n : Nat) (st st' : St V) (h : DOk P x st)
    (hf : flush g n st = .depthExceeded st') : DOk P x st' :=
  flush_depth_props g (DOk P x) (dok_step g hT hP0 hR) (DOk P x) (fun s hs => hs.congr rfl rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl rfl) n st st' (h.congr rfl rfl rfl) hf

theorem dok_flushError (n : Nat) (st st' : St V) (h : DOk P x st)
    (hf : flush g n st = .error st') : DOk P x st' :=
  flush_error_props g (DOk P x) (dok_step g hT hP0 hR) (DOk P x) (fun s hs => hs.congr rfl rfl rfl)
    (fun s _ _ _ hs => hs.congr rfl rfl rfl) n st st' (h.congr rfl rfl rfl) hf

omit hP0 hR in
theorem dok_destroyTop (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (destroyTop g e st) := by
  unfold destroyTop
  split
  · exact h
  · exact dok_destroy g hT _ e st rfl h

omit hT hR in
theorem dok_createTop (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (createTop g e st) := by
  unfold createTop
  split
  · exact (dok_fresh hP0 e st h).congr rfl rfl rfl
  · exact h

omit hT hP0 hR in
theorem dok_pause (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (pause g e st) := by
  unfold pause
  split
  · exact h
  · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
    rw [h1]; exact h.congr rfl rfl rfl

omit hT hP0 hR in
theorem dok_resumeRec (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n → DOk P x st →
    DOk P x (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h
  rw [resumeRec_eq]
  split
  · exact h
  · refine foldl_induct (I := DOk P x) _ _ ?_ ?_
    · split
      · split
        · exact h.congr rfl rfl rfl
        · exact h.congr rfl rfl rfl
      · exact h
    · intro a c hc h1
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl h1

omit hT hP0 hR in
theorem dok_resume (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (resume g e st) :=
  dok_resumeRec g e _ e _ rfl (h.congr rfl rfl rfl)

omit hT hP0 hR in
theorem dok_suspend (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (suspend g e st) := by
  unfold suspend
  split
  · exact h
  · rw [h.td e]; exact h

theorem dok_resumeOwned (e : Nat) (st : St V) (h : DOk P x st) : DOk P x (resumeOwned g e st) := by
  unfold resumeOwned
  split
  · exact (dok_runEffect g hT hP0 hR _ e st rfl h).congr rfl rfl rfl
  · exact h

end frame

/-! ## Frames of a run of an effect -/

section runframe
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- An effect function that never writes the source `i` (sec-updatereaction): on every path of
    its program, no `write` is to `i`. -/
inductive NoWriteAt (i : Nat) : Eff V → Prop
  | done : NoWriteAt i .done
  | read (s : Sig) (k : V → Eff V) : (∀ v, NoWriteAt i (k v)) → NoWriteAt i (.read s k)
  | write (j : Nat) (v : V) (next : Eff V) : j ≠ i → NoWriteAt i next → NoWriteAt i (.write j v next)
  | readU (s : Sig) (k : V → Eff V) : (∀ v, NoWriteAt i (k v)) → NoWriteAt i (.readU s k)
  | throw : NoWriteAt i .throw

theorem set_effDeps (st : St V) (i : Nat) (v : V) : (SvelteReactivity.set g st i v).effDeps = st.effDeps := by
  unfold SvelteReactivity.set; split
  · rfl
  · simp [mark]

theorem set_src_other (st : St V) (i j : Nat) (v : V) (hj : j ≠ i) :
    (SvelteReactivity.set g st i v).src.val j = st.src.val j ∧ (SvelteReactivity.set g st i v).src.ver j = st.src.ver j := by
  unfold SvelteReactivity.set; split
  · exact ⟨rfl, rfl⟩
  · simp [mark, fset_ne _ _ hj]

/-- The run of an effect function changes no [[Deps]] (they are committed after it,
    sec-commitdependencies). -/
theorem execEff_effDeps (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).1.effDeps = st.effDeps
  | .done, _, _, _ => rfl
  | .read s k, acc, ws, st => by
    simp only [execEff]; rw [execEff_effDeps e _ _ _ _]
  | .write i v next, acc, ws, st => by
    simp only [execEff]; rw [execEff_effDeps e _ _ _ _, set_effDeps]
  | .readU s k, acc, ws, st => by
    simp only [execEff]; rw [execEff_effDeps e _ _ _ _]
  | .throw, _, _, _ => rfl

/-- A run of an effect function that does not write the source `j` keeps its value and version
    (sec-set). -/
theorem execEff_src_other (e j : Nat) : ∀ (p : Eff V), NoWriteAt j p →
    ∀ (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).1.src.val j = st.src.val j ∧
      (execEff g e p acc ws st).1.src.ver j = st.src.ver j
  | .done, _, _, _, _ => ⟨rfl, rfl⟩
  | .read s k, h, acc, ws, st => by
    cases h with
    | read _ _ hk =>
      simp only [execEff]
      exact execEff_src_other e j _ (hk _) _ _ _
  | .write i v next, h, acc, ws, st => by
    cases h with
    | write _ _ _ hij hn =>
      simp only [execEff]
      obtain ⟨a, b⟩ := execEff_src_other e j next hn _ _ (SvelteReactivity.set g st i v)
      obtain ⟨c, d⟩ := set_src_other g st i j v (Ne.symm hij)
      exact ⟨a.trans c, b.trans d⟩
  | .readU s k, h, acc, ws, st => by
    cases h with
    | readU _ _ hk =>
      simp only [execEff]
      exact execEff_src_other e j _ (hk _) _ _ _
  | .throw, _, _, _, _ => ⟨rfl, rfl⟩

theorem selfInval_effDeps (e : Nat) : ∀ (ws : List Nat) (st : St V),
    (selfInval e ws st).effDeps = st.effDeps
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).effDeps = st.effDeps
    rw [selfInval_effDeps e ws]
    unfold siStep scheduleEffect
    split
    · rfl
    · split <;> rfl

theorem recheck_effDeps (e : Nat) (st : St V) : (recheck e st).effDeps = st.effDeps := by
  unfold recheck scheduleEffect; split <;> rfl

theorem selfInvalIf_effDeps (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    (selfInvalIf e acc ws st).effDeps = st.effDeps := by
  unfold selfInvalIf; split
  · exact selfInval_effDeps e ws st
  · rfl

/-- A run of the effect `e` changes the [[Deps]] of no other effect (sec-commitdependencies). -/
theorem runEff_effDeps_other (e y : Nat) (hy : y ≠ e) (st : St V) :
    (runEff g e st).effDeps y = st.effDeps y := by
  unfold runEff
  have h0 := execEff_effDeps g e (g.eff e) [] [] (runStart e st)
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0
  dsimp only
  split
  · show (commitAbrupt g e _ r.1).effDeps y = _
    simp [commitAbrupt, fset_ne _ _ hy, h0, runStart]
  · show (recheck e (selfInvalIf e _ _ (commitEff g e _ r.1))).effDeps y = _
    rw [recheck_effDeps, selfInvalIf_effDeps]
    simp [commitEff, fset_ne _ _ hy, h0, runStart]

/-- A run of an effect whose function does not write the source `j` keeps its value and version
    (sec-runeffect). -/
theorem runEff_src_other (e j : Nat) (hw : NoWriteAt j (g.eff e)) (st : St V) :
    (runEff g e st).src.val j = st.src.val j ∧ (runEff g e st).src.ver j = st.src.ver j := by
  rw [StateExt.runEff_src]
  exact execEff_src_other g e j _ hw _ _ _

end runframe

/-! ## The other operations of the machine -/

section ops
variable {V : Type} [Inhabited V] [DecidableEq V]

/-- The operations of the machine other than Set and flushes (sec-createeffect,
    sec-destroyeffect, sec-pauseeffect, sec-resumeeffect, sec-suspendownedeffects,
    sec-resumeownedeffects, sec-get): the lifecycle of the effects of blocks, transitions and async
    work, and a Get outside any reaction. -/
inductive MOp where
  | destroy (e : Nat)
  | createTop (e : Nat)
  | pause (e : Nat)
  | resume (e : Nat)
  | suspend (e : Nat)
  | resumeOwned (e : Nat)
  | get (s : Sig)

/-- An operation of the machine. -/
def mOp (g : Graph V) (st : St V) : MOp → St V
  | .destroy e => destroyTop g e st
  | .createTop e => createTop g e st
  | .pause e => pause g e st
  | .resume e => resume g e st
  | .suspend e => suspend g e st
  | .resumeOwned e => resumeOwned g e st
  | .get s => { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }

theorem mOp_reach {g : Graph V} {st : St V} (h : Reachable g st) : ∀ o, Reachable g (mOp g st o)
  | .destroy e => .destroy e h
  | .createTop e => .createTop e h
  | .pause e => .pause e h
  | .resume e => .resume e h
  | .suspend e => .suspend e h
  | .resumeOwned e => .resumeOwned e h
  | .get s => .get s h

/-- Every operation of the machine keeps a property `DOk P x` that every run of an effect keeps
    (`SvelteRender/Rows1112Frame.lean`). -/
theorem dok_mOp (g : Graph V) {P : Src V → List (Dep V) → Prop} {x : Nat}
    (hT : ∀ e deps, g.teardown e deps = none) (hP0 : ∀ σ deps, P σ deps → P σ [])
    (hR : ∀ e st, DOk P x st → P (runEff g e st).src ((runEff g e st).effDeps x))
    (st : St V) (h : DOk P x st) : ∀ o, DOk P x (mOp g st o)
  | .destroy e => dok_destroyTop g hT e st h
  | .createTop e => dok_createTop g hP0 e st h
  | .pause e => dok_pause g e st h
  | .resume e => dok_resume g e st h
  | .suspend e => dok_suspend g e st h
  | .resumeOwned e => dok_resumeOwned g hT hP0 hR e st h
  | .get s => h.congr rfl rfl rfl

end ops

end SvelteRender.Rows1112
