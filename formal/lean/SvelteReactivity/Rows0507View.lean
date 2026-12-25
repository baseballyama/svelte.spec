/-
  Annex D.1, the teardown view of a flush with several batches, on the base machine
  (sec-annex-d-lean-rows-05-07).

  The base machine (`Lifecycle.lean`) processes the batches of a flush one after the other: the
  traversals of a batch (step 5 of sec-processbatch), then its end (steps 6 to 12), whose user
  effects write into the next batch. Its teardowns read through the teardown view (`viewSrc`,
  `viewVal`, sec-teardownvalue), which RecordPreviousValue (`recPrev`, `recView`,
  sec-recordpreviousvalue), TeardownWrite (the write case of `runTd`, sec-teardownwrite) and step
  12 of ProcessBatch (`prune`) maintain incrementally. This file states what that view is,
  declaratively, in terms of the values that the sources had when the batch started:

  * every operation of a flush is a sequence of elementary steps (`VSteps`): a Set made by user
    code (an effect function, sec-set), a Set made by a teardown followed by TeardownWrite, or a
    change of anything but the sources, [[Previous]] and the teardown view. The decomposition
    lemmas (`runEffect_path`, `pass_path`, ...) follow the definitions; that every read of a
    teardown happens at a state of the decomposition is proved in `Rows0507Reads.lean`, with a
    read-logging copy of the operations (`RPath`);
  * during the traversals of a batch (`TInv`), the teardown view is the state of the sources when
    the batch started, except the sources that a teardown wrote since the last write of user code
    to them in the batch, which have their current value (`traversal_view`);
  * every flush of a reachable state starts its first batch with the values that the sources had
    at the end of the previous flush (`flush_start`), and each batch that a step commits starts the
    next one with the values that the sources had when its user effects started (`step_view`);
  * while the user effects of a batch run (`commit_start`), a source written by them has the value it had
    when they started, another source written by the batch has the value it had when the batch
    started (`commit_view`): the view combines two states, and `Rows0507ViewExamples.lean` shows
    a teardown that reads a pair of values that the sources never had together.

  Clause references: sec-teardown-view, sec-teardownwrite, sec-teardownvalue,
  sec-recordpreviousvalue, sec-processbatch, sec-flushbatch, sec-runteardown, sec-runeffect,
  sec-destroyeffect, sec-createeffect, sec-set, reactivity.inv.teardown-view,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes,
  reactivity.effect.teardown-view-batches.
-/
import SvelteReactivity.LifecycleProofs

namespace SvelteReactivity.TView

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-! ### Elementary steps -/

/-- A write made while a teardown runs: Set (sec-set), then TeardownWrite (step 2 of
  sec-recordpreviousvalue, sec-teardownwrite) removes the entry of the source from the teardown
  view. This is the write case of `runTd`. -/
def tdw (st : St V) (i : Nat) (v : V) : St V :=
  { set g st i v with tview := fset (set g st i v).tview i none }

/-- Two states agree on what the teardown view depends on: the sources, [[Previous]] of the
  current batch, the entries of TeardownView and whether it exists (sec-teardown-view). -/
def VSame (st st' : St V) : Prop :=
  st'.src = st.src ∧ st'.prev = st.prev ∧ st'.tview = st.tview ∧ st'.flushing = st.flushing

theorem VSame.refl (st : St V) : VSame st st := ⟨rfl, rfl, rfl, rfl⟩

theorem VSame.trans {a b c : St V} (h1 : VSame a b) (h2 : VSame b c) : VSame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- An elementary step of the operations of the machine, with the sources that a teardown wrote
  (`W`, a ghost): a Set made by user code (an effect function, sec-set), after which the source has
  been written by user code; a Set made by a teardown, with TeardownWrite (sec-teardownwrite),
  after which it has been written by a teardown; or a change of anything else. A Set of a value
  that the source's equality function finds equal is no change (step 1 of sec-internalset). -/
inductive VStep : St V × (Nat → Bool) → St V × (Nat → Bool) → Prop
  | user (st : St V) (W : Nat → Bool) (i : Nat) (v : V) :
      VStep (st, W) (set g st i v, if g.srcEquals i v (st.src.val i) = true then W else fset W i false)
  | td (st : St V) (W : Nat → Bool) (i : Nat) (v : V) :
      VStep (st, W) (tdw g st i v, fset W i true)
  | frame (st st' : St V) (W : Nat → Bool) : VSame st st' → VStep (st, W) (st', W)

/-- Sequences of elementary steps. -/
inductive VSteps : St V × (Nat → Bool) → St V × (Nat → Bool) → Prop
  | refl (p : St V × (Nat → Bool)) : VSteps p p
  | tail {p q r : St V × (Nat → Bool)} : VSteps p q → VStep g q r → VSteps p r

theorem VSteps.trans {p q r : St V × (Nat → Bool)} (h1 : VSteps g p q) (h2 : VSteps g q r) :
    VSteps g p r := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

/-- An operation goes from `st` to `st'` by elementary steps, whatever the ghost `W`. -/
def Path (st st' : St V) : Prop := ∀ W, ∃ W', VSteps g (st, W) (st', W')

theorem Path.refl (st : St V) : Path g st st := fun W => ⟨W, .refl _⟩

theorem Path.trans {a b c : St V} (h1 : Path g a b) (h2 : Path g b c) : Path g a c := by
  intro W
  obtain ⟨W1, p1⟩ := h1 W
  obtain ⟨W2, p2⟩ := h2 W1
  exact ⟨W2, p1.trans g p2⟩

theorem Path.frame {a b : St V} (h : VSame a b) : Path g a b :=
  fun W => ⟨W, .tail (.refl _) (.frame a b W h)⟩

theorem Path.pre {a b c : St V} (p : Path g b c) (h : VSame a b) : Path g a c :=
  (Path.frame g h).trans g p

theorem Path.post {a b c : St V} (p : Path g a b) (h : VSame b c) : Path g a c :=
  p.trans g (Path.frame g h)

theorem Path.set (st : St V) (i : Nat) (v : V) : Path g st (set g st i v) :=
  fun W => ⟨_, .tail (.refl _) (.user st W i v)⟩

/-- A write of the running effect `e` changes the statuses and the schedule only as to `e`. -/
theorem Path.setBy (e : Nat) (st : St V) (i : Nat) (v : V) : Path g st (setBy g e st i v) :=
  (Path.set g st i v).post g ⟨rfl, rfl, rfl, rfl⟩

theorem Path.tdw (st : St V) (i : Nat) (v : V) : Path g st (tdw g st i v) :=
  fun W => ⟨_, .tail (.refl _) (.td st W i v)⟩

theorem foldl_path {α : Type} (f : St V → α → St V) (l : List α)
    (hf : ∀ a x, x ∈ l → Path g a (f a x)) : ∀ (st : St V), Path g st (l.foldl f st) := by
  induction l with
  | nil => intro st; exact Path.refl g st
  | cons x l ih =>
    intro st
    simp only [List.foldl_cons]
    exact (hf st x (by simp)).trans g (ih (fun a y hy => hf a y (by simp [hy])) _)

/-! ### Every operation is a sequence of elementary steps -/

/-- A teardown (sec-runteardown): its reads change nothing, its writes are `tdw`. -/
theorem runTd_path : ∀ (p : Eff V) (st : St V), Path g st (runTd g p st)
  | .done, st => Path.refl g st
  | .throw, st => Path.refl g st
  | .read _ k, st => by simp only [runTd]; exact runTd_path _ st
  | .readU _ k, st => by simp only [runTd]; exact runTd_path _ st
  | .write i v next, st => by
    simp only [runTd]
    exact (Path.tdw g st i v).trans g (runTd_path next _)

theorem runTeardown_path (d : Bool) (e : Nat) (st : St V) : Path g st (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact Path.refl g st
  · rename_i p _
    exact Path.pre g (runTd_path g p _) (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem destroyTail_path (e : Nat) (st : St V) : Path g st (destroyTail g e st) := by
  unfold destroyTail
  dsimp only
  have h := runTeardown_path g true e
    ({ st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } : St V)
  exact Path.post g (Path.pre g h (by exact ⟨rfl, rfl, rfl, rfl⟩)) (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem destroy_path : ∀ (n e : Nat) (st : St V), g.nEff - e = n → Path g st (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  refine Path.trans g ?_ (destroyTail_path g e _)
  unfold destroyKids
  refine foldl_path g _ _ (fun a c hc => ?_) st
  split
  · have := (mem_children g).mp hc
    exact ih (g.nEff - c) (by omega) c a rfl
  · exact Path.refl g a

theorem destroyKids_path (P : Nat → Bool) (e : Nat) (st : St V) :
    Path g st (destroyKids g P e st) := by
  unfold destroyKids
  refine foldl_path g _ _ (fun a c _ => ?_) st
  split
  · exact destroy_path g _ c a rfl
  · exact Path.refl g a

theorem fresh_same (c : Nat) (st : St V) : VSame st (fresh c st) := (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem createStep_path (run : St V → St V) (c : Nat) (st : St V)
    (hrun : Path g (fresh c st) (run (fresh c st))) : Path g st (createStep g run c st) := by
  unfold createStep
  split
  · split
    · exact Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
    · exact (Path.frame g (fresh_same c st)).trans g hrun
  · exact Path.refl g st

/-- The run of an effect function (sec-updatereaction): reads change only the deriveds, writes are
  Sets made by user code. -/
theorem execEff_path (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    Path g st (execEff g e p acc ws st).1
  | .done, _, _, st => Path.refl g st
  | .throw, _, _, st => Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
  | .read s k, acc, ws, st => by
    simp only [execEff]
    exact Path.pre g (execEff_path e _ _ _ _) (by exact ⟨rfl, rfl, rfl, rfl⟩)
  | .readU s k, acc, ws, st => by
    simp only [execEff]
    exact Path.pre g (execEff_path e _ _ _ _) (by exact ⟨rfl, rfl, rfl, rfl⟩)
  | .write i v next, acc, ws, st => by
    simp only [execEff]
    exact (Path.setBy g e st i v).trans g (execEff_path e next _ _ _)

theorem scheduleEffect_same (st : St V) (e : Nat) (s : Status) :
    VSame st (scheduleEffect st e s) := (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem siStep_same (e : Nat) (st : St V) (i : Nat) : VSame st (siStep e st i) := by
  unfold siStep
  split
  · exact scheduleEffect_same st e _
  · split
    · exact scheduleEffect_same st e _
    · exact VSame.refl st

theorem selfInvalIf_same (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    VSame st (selfInvalIf e acc ws st) := by
  unfold selfInvalIf
  split
  · unfold selfInval
    exact foldl_induct (I := fun a => VSame st a) _ _ (VSame.refl st)
      (fun b i _ hb => hb.trans (siStep_same e b i))
  · exact VSame.refl st

theorem recheck_same (e : Nat) (st : St V) : VSame st (recheck e st) := by
  unfold recheck
  split
  · exact scheduleEffect_same st e _
  · exact VSame.refl st

theorem runEff_path (e : Nat) (st : St V) : Path g st (runEff g e st) := by
  unfold runEff
  dsimp only
  have h0 := Path.pre g (execEff_path g e (g.eff e) [] [] (runStart e st)) (a := st) (by exact ⟨rfl, rfl, rfl, rfl⟩)
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0 ⊢
  obtain ⟨st3, acc, ws⟩ := r
  dsimp only at h0 ⊢
  split
  · exact Path.post g h0 (by exact ⟨rfl, rfl, rfl, rfl⟩)
  · refine Path.post g h0 ?_
    have h3 : VSame st3 (commitEff g e acc st3) := ⟨rfl, rfl, rfl, rfl⟩
    have h2 := selfInvalIf_same e acc ws (commitEff g e acc st3)
    have h1 := recheck_same e (selfInvalIf e acc ws (commitEff g e acc st3))
    exact ((h3.trans h2).trans h1).trans (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem runBody_path (e : Nat) (st : St V) : Path g st (runBody g e st) := by
  unfold runBody
  dsimp only
  exact Path.post g ((destroyKids_path g (destroyable g e) e st).trans g
    ((runTeardown_path g false e _).trans g (runEff_path g e _))) (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem boundaryUp_path : ∀ (a : Nat) (st : St V), Path g st (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUp]
  split
  · split
    · exact (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (destroyKids_path g _ a _)
    · exact Path.refl g st
  · split
    · exact Path.refl g st
    · rename_i p _
      split
      · rename_i hp
        split
        · exact Path.refl g st
        · exact ih p hp st
      · exact Path.refl g st

theorem invokeBoundary_path (a : Nat) (st : St V) : Path g st (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
  · exact boundaryUp_path g a st

theorem handleError_path (e : Nat) (st : St V) : Path g st (handleError g e st) := by
  unfold handleError
  split
  · dsimp only
    have h1 := (Path.frame g (a := st) (b := { st with exc := false }) (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g
      (destroy_path g _ e { st with exc := false } rfl)
    split
    · exact h1.trans g (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩))
    · exact h1.trans g ((Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (invokeBoundary_path g _ _))
  · exact invokeBoundary_path g e st

/-- RunEffect (sec-runeffect), with the children that its run creates (sec-createeffect), is a
  sequence of elementary steps. -/
theorem runEffect_path : ∀ (n e : Nat) (st : St V), g.nEff - e = n → Path g st (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [runEffect_eq]
  split
  · exact Path.refl g st
  · split
    · exact (runBody_path g e st).trans g (handleError_path g e _)
    · refine (runBody_path g e st).trans g (foldl_path g _ _ (fun a c hc => ?_) _)
      split
      · have := (mem_children g).mp hc
        exact createStep_path g _ c a (ih (g.nEff - c) (by omega) c _ rfl)
      · exact Path.refl g a

theorem isDirtyEff_same (st : St V) (e : Nat) : VSame st (isDirtyEff g st e).2 := by
  unfold isDirtyEff
  split
  · exact VSame.refl st
  · exact VSame.refl st
  · dsimp only
    split
    · exact (by exact ⟨rfl, rfl, rfl, rfl⟩)
    · exact (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem visit_path (st : St V) (e : Nat) : Path g st (visit g st e) := by
  unfold visit
  split
  · exact Path.refl g st
  · split
    · dsimp only
      split
      · exact (Path.frame g (isDirtyEff_same g st e)).trans g (runEffect_path g _ e _ rfl)
      · exact Path.frame g (isDirtyEff_same g st e)
    · exact Path.refl g st

theorem visits_path (l : List Nat) (st : St V) : Path g st (l.foldl (visit g) st) :=
  foldl_path g _ l (fun a x _ => visit_path g a x) st

/-- A traversal of a batch (step 5.c of sec-processbatch) is a sequence of elementary steps. -/
theorem pass_path (st : St V) : Path g st (pass g st) := by
  unfold pass
  exact (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (visits_path g _ _)

/-! ### Operations outside a flush -/

theorem pauseRec_path : ∀ (n e : Nat) (st : St V), g.nEff - e = n → Path g st (pauseRec g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [pauseRec_eq]
  refine (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (foldl_path g _ _ (fun a c hc => ?_) _)
  split
  · exact Path.refl g a
  · have := (mem_children g).mp hc
    exact ih (g.nEff - c) (by omega) c a rfl

theorem pause_path (e : Nat) (st : St V) : Path g st (pause g e st) := by
  unfold pause
  split
  · exact Path.refl g st
  · exact (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (pauseRec_path g _ e _ rfl)

theorem resumeRec_path (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    Path g st (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact Path.refl g st
  · refine Path.trans g (b := if st.inert e = true then
        (if (({ st with inert := fset st.inert e false } : St V).effStatus e ≠ .clean ∧
          ({ st with inert := fset st.inert e false } : St V).dead e = false ∧ e < g.nEff) then
          scheduleEffect { st with inert := fset st.inert e false } e .maybeDirty
        else { st with inert := fset st.inert e false }) else st) ?_ ?_
    · split
      · split
        · exact Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
        · exact Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
      · exact Path.refl g st
    · refine foldl_path g _ _ (fun a c hc => ?_) _
      have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl

theorem resume_path (e : Nat) (st : St V) : Path g st (resume g e st) :=
  (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)).trans g (resumeRec_path g e _ e _ rfl)

theorem suspend_path (e : Nat) (st : St V) : Path g st (suspend g e st) := by
  unfold suspend
  split
  · exact Path.refl g st
  · split
    · exact Path.refl g st
    · rename_i p _
      dsimp only
      exact Path.pre g ((runTd_path g p _).trans g (Path.pre g (destroyKids_path g _ e _)
        (by exact ⟨rfl, rfl, rfl, rfl⟩))) (by exact ⟨rfl, rfl, rfl, rfl⟩)

theorem resumeOwned_path (e : Nat) (st : St V) : Path g st (resumeOwned g e st) := by
  unfold resumeOwned
  split
  · dsimp only
    exact (runEffect_path g _ e st rfl).trans g (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩))
  · exact Path.refl g st

theorem destroyTop_path (e : Nat) (st : St V) : Path g st (destroyTop g e st) := by
  unfold destroyTop
  split
  · exact Path.refl g st
  · exact destroy_path g _ e st rfl

theorem createTop_path (e : Nat) (st : St V) : Path g st (createTop g e st) := by
  unfold createTop
  split
  · exact Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)
  · exact Path.refl g st

/-! ### The values that a teardown sees -/

/-- [[Previous]] of the current batch records, for each source it has an entry for, the value
  that the source had when the batch started (`a`), and a source without an entry still has that
  value (step 1 of sec-recordpreviousvalue). -/
structure PI (a : Nat → V) (st : St V) : Prop where
  pnone : ∀ i, st.prev i = none → st.src.val i = a i
  psome : ∀ i e, st.prev i = some e → e.1 = a i

theorem recPrev_apply (st : St V) (i j : Nat) :
    recPrev st i j = if st.prev i = none ∧ j = i then some (st.src.val i, st.src.ver i) else st.prev j := by
  unfold recPrev
  by_cases h : st.prev i = none
  · by_cases hj : j = i
    · subst hj; simp [h]
    · simp [h, hj, fset_apply]
  · simp [h]

theorem recPrev_self (st : St V) (i : Nat) : recPrev st i i ≠ none := by
  rw [recPrev_apply]
  by_cases h : st.prev i = none
  · simp [h]
  · simp [h]

theorem set_fields (st : St V) (i : Nat) (v : V) (h : ¬ g.srcEquals i v (st.src.val i) = true) :
    (set g st i v).src.val = fset st.src.val i v ∧ (set g st i v).prev = recPrev st i ∧
    (set g st i v).tview = recView st i ∧ (set g st i v).flushing = st.flushing := by
  rw [set_ne g st i v h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem set_flushing (st : St V) (i : Nat) (v : V) : (set g st i v).flushing = st.flushing :=
  (set_life g st i v).2.2.2.2.2.1

theorem PI.set {a : Nat → V} {st : St V} (h : PI a st) (i : Nat) (v : V) : PI a (set g st i v) := by
  by_cases he : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v he]; exact h
  · obtain ⟨h1, h2, _, _⟩ := set_fields g st i v he
    constructor
    · intro j hj
      rw [h2] at hj
      rw [h1]
      by_cases hji : j = i
      · subst hji; exact absurd hj (recPrev_self st j)
      · rw [fset_ne _ _ hji]; rw [recPrev_apply] at hj; simp [hji] at hj; exact h.pnone j hj
    · intro j e hj
      rw [h2, recPrev_apply] at hj
      split at hj
      · rename_i hc; obtain ⟨hn, rfl⟩ := hc
        cases hj; exact h.pnone j hn
      · exact h.psome j e hj

/-- The invariant of the teardown view while a batch is processed: [[Previous]] of the current
  batch is as `PI a'` says, and each entry of TeardownView is: none for a source that a teardown
  wrote since the last write of user code to it in the current batch (`W`); else the entry of
  [[Previous]] of the current batch, if any; else none for a source that a teardown wrote in the
  previous batch (`Wo`), and otherwise the entry of [[Previous]] of the previous batch (`p0`), which
  recorded the values `a` that the sources had when that batch started. During the traversals of a
  batch there is no previous batch (`p0` empty, `TInv`); while the user effects of a batch run,
  their writes go to the next batch and the entries of the batch remain (`commit_start`, steps 6 to 12 of
  sec-processbatch). -/
structure VInv (a : Nat → V) (p0 : Nat → Option (V × Nat)) (Wo : Nat → Bool) (a' : Nat → V)
    (W : Nat → Bool) (st : St V) : Prop where
  fl : st.flushing = true
  pi : PI a' st
  tv : ∀ i, st.tview i = if W i = true then none else
    if (st.prev i).isSome = true then st.prev i else if Wo i = true then none else p0 i
  old : ∀ i e, p0 i = some e → e.1 = a i

theorem VInv.step {a a' : Nat → V} {p0 : Nat → Option (V × Nat)} {Wo : Nat → Bool}
    {p q : St V × (Nat → Bool)} (hs : VStep g p q) (h : VInv a p0 Wo a' p.2 p.1) :
    VInv a p0 Wo a' q.2 q.1 := by
  cases hs with
  | user st W i v =>
    dsimp only at h ⊢
    by_cases he : g.srcEquals i v (st.src.val i) = true
    · simp only [he, ↓reduceIte]; rw [set_eq_self g st i v he]; exact h
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, h2, h3, h4⟩ := set_fields g st i v he
      refine ⟨by rw [h4]; exact h.fl, h.pi.set g i v, fun j => ?_, h.old⟩
      rw [h3, h2]
      unfold recView
      simp only [h.fl, ↓reduceIte]
      by_cases hji : j = i
      · subst hji
        rw [fset_same, fset_same]
        have := recPrev_self st j
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hr : recPrev st j j with
        | none => exact absurd hr this
        | some e => simp
      · rw [fset_ne _ _ hji, fset_ne _ _ hji, h.tv j]
        rw [recPrev_apply]; simp [hji]
  | td st W i v =>
    dsimp only at h ⊢
    unfold tdw
    by_cases he : g.srcEquals i v (st.src.val i) = true
    · rw [set_eq_self g st i v he]
      refine ⟨h.fl, ⟨h.pi.1, h.pi.2⟩, fun j => ?_, h.old⟩
      by_cases hji : j = i
      · subst hji; simp
      · simp only [fset_ne _ _ hji]; exact h.tv j
    · obtain ⟨_, h2, h3, h4⟩ := set_fields g st i v he
      refine ⟨by show (set g st i v).flushing = true; rw [h4]; exact h.fl,
        ⟨(h.pi.set g i v).1, (h.pi.set g i v).2⟩, fun j => ?_, h.old⟩
      show fset (set g st i v).tview i none j = _
      by_cases hji : j = i
      · subst hji; simp
      · rw [fset_ne _ _ hji, fset_ne _ _ hji, h3, h2]
        unfold recView
        simp only [h.fl, ↓reduceIte]
        rw [fset_ne _ _ hji, h.tv j, recPrev_apply]
        simp [hji]
  | frame st st' W hv =>
    dsimp only at h ⊢
    obtain ⟨e1, e2, e3, e4⟩ := hv
    refine ⟨by rw [e4]; exact h.fl, ⟨fun j hj => ?_, fun j e hj => ?_⟩, fun j => ?_, h.old⟩
    · rw [e1]; rw [e2] at hj; exact h.pi.pnone j hj
    · rw [e2] at hj; exact h.pi.psome j e hj
    · rw [e3, e2]; exact h.tv j

theorem VInv.steps {a a' : Nat → V} {p0 : Nat → Option (V × Nat)} {Wo : Nat → Bool}
    {p q : St V × (Nat → Bool)} (hs : VSteps g p q) (h : VInv a p0 Wo a' p.2 p.1) :
    VInv a p0 Wo a' q.2 q.1 := by
  induction hs with
  | refl => exact h
  | tail _ s ih => exact VInv.step g s ih

/-- What a teardown sees while the user effects of a batch run (`VInv` with a previous batch). -/
theorem VInv.view {a a' : Nat → V} {p0 : Nat → Option (V × Nat)} {Wo W : Nat → Bool} {st : St V}
    (h : VInv a p0 Wo a' W st) (i : Nat) :
    viewSrc st i = if W i = true then st.src.val i else
      if st.prev i = none ∧ Wo i = false ∧ (p0 i).isSome = true then a i else a' i := by
  unfold viewSrc
  simp only [h.fl, Bool.true_eq_false, ↓reduceIte]
  rw [h.tv i]
  by_cases hw : W i = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hp : st.prev i with
    | some e => simp; exact h.pi.psome i e hp
    | none =>
      have hc := h.pi.pnone i hp
      by_cases ho : Wo i = true
      · simp [ho, hc]
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ho, true_and]
        cases hq : p0 i with
        | none => simp [hc]
        | some e => simp; exact h.old i e hq

/-- The invariant of the traversals of a batch that started with the source values `a`: there is
  no previous batch. -/
def TInv (a : Nat → V) (W : Nat → Bool) (st : St V) : Prop :=
  VInv a (fun _ => none) (fun _ => false) a W st

/-- **The teardown view during the traversals of a batch** (reactivity.inv.teardown-view,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes). Let `st` be
  a state of the traversals of a batch that started with the source values `a` (`TInv a W st`, with
  `W` the sources that a teardown wrote since the last write of user code to them in the batch).
  In every state reached from it by elementary steps, a teardown sees, for each source, its value
  when the batch started, except the sources that a teardown wrote since the last write of user
  code to them, which it sees with their current value. -/
theorem traversal_view {a : Nat → V} {W W' : Nat → Bool} {st st' : St V} (h : TInv a W st)
    (hs : VSteps g (st, W) (st', W')) (i : Nat) :
    viewSrc st' i = if W' i = true then st'.src.val i else a i := by
  have h' : TInv a W' st' := VInv.steps g hs h
  rw [VInv.view h' i]
  by_cases hw : W' i = true
  · simp [hw]
  · simp [hw]

/-- The same for deriveds (step 3 of sec-teardownvalue), as `viewVal` defines it: the meaning of
  the derived for the source values of `traversal_view`. This is `traversal_view` under `viewVal`,
  not a separate result; `viewVal` simplifies step 3 of sec-teardownvalue (Annex D.1). -/
theorem traversal_view_val {a : Nat → V} {W W' : Nat → Bool} {st st' : St V} (h : TInv a W st)
    (hs : VSteps g (st, W) (st', W')) (s : Sig) :
    viewVal g st' s = trueVal g ⟨fun i => if W' i = true then st'.src.val i else a i, st'.src.ver⟩ s := by
  unfold viewVal
  congr 2
  funext i
  exact traversal_view g h hs i

/-- A traversal of a batch (step 5.c of sec-processbatch) keeps the invariant: the states in which
  its teardowns run are states of `traversal_view`. -/
theorem pass_view {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st) :
    ∃ W', VSteps g (st, W) (pass g st, W') ∧ TInv a W' (pass g st) := by
  obtain ⟨W', hs⟩ := pass_path g st W
  exact ⟨W', hs, VInv.steps g hs h⟩

/-- The state in which the user effects of a batch start (steps 6 to 9 of sec-processbatch): the
  writes from now on go to a new batch, whose [[Previous]] is empty. -/
def commitStart (st : St V) : St V := { st with prev := fun _ => none }

theorem commit_start {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st) :
    VInv a st.prev W st.src.val (fun _ => false) (commitStart st) := by
  refine ⟨h.fl, ⟨fun _ _ => rfl, fun _ _ hj => by simp [commitStart] at hj⟩, fun i => ?_, fun i e he => ?_⟩
  · simp only [commitStart, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    rw [h.tv i]
    by_cases hw : W i = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      cases hp : st.prev i <;> simp
  · exact h.pi.psome i e he

/-- **The teardown view while the user effects of a batch run** (steps 6 to 12 of
  sec-processbatch, step 3 of sec-recordpreviousvalue). Let the traversals of a batch that started
  with the values `a` end in `st` (`TInv a W st`). In every state reached by the user effects of the
  batch (from `commitStart st`, with `W'` the sources that a teardown wrote since then), a teardown
  sees a source that the user effects wrote (it has an entry in the [[Previous]] of the new batch)
  with the value it had when the user effects started (`st.src.val`); a source that the batch
  wrote and the user effects did not, with the value it had when the batch started (`a`); a source
  that a teardown wrote last, with its current value. -/
theorem commit_view {a : Nat → V} {W W' : Nat → Bool} {st st' : St V} (h : TInv a W st)
    (hs : VSteps g (commitStart st, fun _ => false) (st', W')) (i : Nat) :
    viewSrc st' i = if W' i = true then st'.src.val i else
      if st'.prev i = none ∧ W i = false ∧ (st.prev i).isSome = true then a i else st.src.val i :=
  VInv.view (VInv.steps g hs (commit_start h)) i

/-- The end of a batch (step 12 of sec-processbatch): after the user effects, the entries that the
  next batch did not record are removed, and the next batch starts with the values that the sources
  had when the user effects started. -/
theorem commit_view_next {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st) :
    ∃ W', TInv st.src.val W' (commit g st) := by
  obtain ⟨W', hs⟩ := visits_path g (userRun g st) (commitStart st) (fun _ => false)
  have hc := VInv.steps g hs (commit_start h)
  dsimp only at hc
  show ∃ W', TInv st.src.val W' { ((userRun g st).foldl (visit g) (commitStart st)) with
    tview := prune ((userRun g st).foldl (visit g) (commitStart st)).tview
      ((userRun g st).foldl (visit g) (commitStart st)).prev, held := [], mid := false }
  generalize (userRun g st).foldl (visit g) (commitStart st) = st2 at hc ⊢
  refine ⟨W', ⟨hc.fl, ⟨hc.pi.1, hc.pi.2⟩, fun i => ?_, fun _ _ he => by simp at he⟩⟩
  show prune st2.tview st2.prev i = _
  unfold prune
  rw [hc.tv i]
  by_cases hw : W' i = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hp : st2.prev i with
    | none => simp
    | some e => simp

/-- **A step of a flush** (step 5 of sec-processbatch): unless an exception propagates, either the
  traversal scheduled effects in the batch and the next step traverses the same batch (`mid`), or
  the batch ends and the next batch starts with the values that the sources had when the user
  effects of the batch started. -/
theorem step_view {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st)
    (hx : (step g st).exc = false) :
    ((step g st).mid = true ∧ ∃ W', TInv a W' (step g st)) ∨
    ((step g st).mid = false ∧ ∃ W', TInv (pass g st).src.val W' (step g st)) := by
  obtain ⟨W1, _, h1⟩ := pass_view g h
  unfold step at hx ⊢
  by_cases he : (pass g st).exc = true
  · simp only [he, ↓reduceIte] at hx; simp_all
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    by_cases ha : (pass g st).again = true
    · simp only [ha, ↓reduceIte]
      exact Or.inl ⟨by simp, W1, ⟨h1.fl, ⟨h1.pi.1, h1.pi.2⟩, h1.tv, h1.old⟩⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨W2, h2⟩ := commit_view_next g h1
      exact Or.inr ⟨by simp [commit], W2, h2⟩

/-! ### Reachable states and the start of a flush -/

/-- The reachable states (`Reachable`, sec-annex-d-lean-operations) with the values `a` that the
  sources had when the current batch started: the values at the end of the last flush, or the
  initial values. -/
inductive RAnch : St V → (Nat → V) → Prop
  | init (vals : Nat → V) : RAnch (init g vals) vals
  | set {st : St V} {a : Nat → V} (i : Nat) (v : V) : RAnch st a → RAnch (set g st i v) a
  | get {st : St V} {a : Nat → V} (s : Sig) : RAnch st a →
      RAnch { st with ds := (SvelteReactivity.get g st.src s st.ds).1 } a
  | flushOk {st st' : St V} {a : Nat → V} (n : Nat) : RAnch st a → flush g n st = .ok st' →
      RAnch st' st'.src.val
  | flushDepth {st st' : St V} {a : Nat → V} (n : Nat) : RAnch st a → flush g n st = .depthExceeded st' →
      RAnch st' st'.src.val
  | flushError {st st' : St V} {a : Nat → V} (n : Nat) : RAnch st a → flush g n st = .error st' →
      RAnch st' st'.src.val
  | destroy {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (destroyTop g e st) a
  | createTop {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (createTop g e st) a
  | pause {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (pause g e st) a
  | resume {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (resume g e st) a
  | suspend {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (suspend g e st) a
  | resumeOwned {st : St V} {a : Nat → V} (e : Nat) : RAnch st a → RAnch (resumeOwned g e st) a

theorem RAnch.reachable {st : St V} {a : Nat → V} (h : RAnch g st a) : Reachable g st := by
  induction h with
  | init vals => exact .init vals
  | set i v _ ih => exact .set i v ih
  | get s _ ih => exact .get s ih
  | flushOk n _ hf ih => exact .flushOk n ih hf
  | flushDepth n _ hf ih => exact .flushDepth n ih hf
  | flushError n _ hf ih => exact .flushError n ih hf
  | destroy e _ ih => exact .destroy e ih
  | createTop e _ ih => exact .createTop e ih
  | pause e _ ih => exact .pause e ih
  | resume e _ ih => exact .resume e ih
  | suspend e _ ih => exact .suspend e ih
  | resumeOwned e _ ih => exact .resumeOwned e ih

theorem reachable_anchor {st : St V} (h : Reachable g st) : ∃ a, RAnch g st a := by
  induction h with
  | init vals => exact ⟨vals, .init vals⟩
  | set i v _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .set i v h⟩
  | get s _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .get s h⟩
  | flushOk n _ hf ih => obtain ⟨a, h⟩ := ih; exact ⟨_, .flushOk n h hf⟩
  | flushDepth n _ hf ih => obtain ⟨a, h⟩ := ih; exact ⟨_, .flushDepth n h hf⟩
  | flushError n _ hf ih => obtain ⟨a, h⟩ := ih; exact ⟨_, .flushError n h hf⟩
  | destroy e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .destroy e h⟩
  | createTop e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .createTop e h⟩
  | pause e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .pause e h⟩
  | resume e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .resume e h⟩
  | suspend e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .suspend e h⟩
  | resumeOwned e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .resumeOwned e h⟩

/-- Outside a flush, TeardownView is null and [[Previous]] is as `PI` says. -/
def OInv (a : Nat → V) (st : St V) : Prop := st.flushing = false ∧ PI a st

theorem OInv.step {a : Nat → V} {p q : St V × (Nat → Bool)} (hs : VStep g p q) (h : OInv a p.1) :
    OInv a q.1 := by
  cases hs with
  | user st W i v => exact ⟨by rw [set_flushing]; exact h.1, h.2.set g i v⟩
  | td st W i v => exact ⟨by show (set g st i v).flushing = false; rw [set_flushing]; exact h.1,
      ⟨fun j hj => (h.2.set g i v).pnone j hj, fun j e hj => (h.2.set g i v).psome j e hj⟩⟩
  | frame st st' W hv =>
    obtain ⟨e1, e2, _, e4⟩ := hv
    refine ⟨by rw [e4]; exact h.1, fun j hj => ?_, fun j e hj => ?_⟩
    · rw [e1]; rw [e2] at hj; exact h.2.pnone j hj
    · rw [e2] at hj; exact h.2.psome j e hj

theorem OInv.path {a : Nat → V} {st st' : St V} (hp : Path g st st') (h : OInv a st) : OInv a st' := by
  obtain ⟨W', hs⟩ := hp (fun _ => false)
  have : ∀ p q, VSteps g p q → OInv a p.1 → OInv a q.1 := by
    intro p q hs
    induction hs with
    | refl => exact id
    | tail _ s ih => exact fun h => OInv.step g s (ih h)
  exact this _ _ hs h

theorem flush_end {n : Nat} {st st' : St V}
    (h : flush g n st = .ok st' ∨ flush g n st = .depthExceeded st' ∨ flush g n st = .error st') :
    OInv st'.src.val st' := by
  unfold flush at h
  split at h <;> rcases h with h | h | h <;> cases h <;>
    exact ⟨rfl, fun _ _ => rfl, fun _ _ hj => by simp at hj⟩

theorem RAnch.inv {st : St V} {a : Nat → V} (h : RAnch g st a) : OInv a st := by
  induction h with
  | init vals => exact ⟨rfl, fun _ _ => rfl, fun _ _ hj => by simp [SvelteReactivity.init] at hj⟩
  | set i v _ ih => exact OInv.path g (Path.set g _ i v) ih
  | get s _ ih => exact OInv.path g (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)) ih
  | flushOk n _ hf _ => exact flush_end g (.inl hf)
  | flushDepth n _ hf _ => exact flush_end g (.inr (.inl hf))
  | flushError n _ hf _ => exact flush_end g (.inr (.inr hf))
  | destroy e _ ih => exact OInv.path g (destroyTop_path g e _) ih
  | createTop e _ ih => exact OInv.path g (createTop_path g e _) ih
  | pause e _ ih => exact OInv.path g (pause_path g e _) ih
  | resume e _ ih => exact OInv.path g (resume_path g e _) ih
  | suspend e _ ih => exact OInv.path g (suspend_path g e _) ih
  | resumeOwned e _ ih => exact OInv.path g (resumeOwned_path g e _) ih

/-- **The first batch of a flush** (step 1 of sec-flushbatch). In every reachable state, the
  flush starts the traversals of its first batch with the invariant `TInv a`, where `a` are the
  values that the sources had at the end of the previous flush (or the initial values): the batch
  of the writes made since then. -/
theorem flush_start {st : St V} {a : Nat → V} (h : RAnch g st a) :
    TInv a (fun _ => false) { st with flushing := true, tview := st.prev, mid := false, exc := false } := by
  have hi := h.inv
  refine ⟨rfl, ⟨hi.2.pnone, hi.2.psome⟩, fun i => ?_, fun _ _ he => by simp at he⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases st.prev i <;> simp

/-- Every reachable state has an anchor, so `flush_start` applies to every flush. -/
theorem flush_start_reachable {st : St V} (h : Reachable g st) :
    ∃ a, TInv a (fun _ => false) { st with flushing := true, tview := st.prev, mid := false, exc := false } := by
  obtain ⟨a, ha⟩ := reachable_anchor g h
  exact ⟨a, flush_start g ha⟩

end

end SvelteReactivity.TView
