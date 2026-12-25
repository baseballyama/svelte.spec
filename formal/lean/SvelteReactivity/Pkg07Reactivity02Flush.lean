/-
  Annex D.1, package 07-reactivity-02: the history of a flush, and of the operations outside a flush
  that call teardowns, with the values that TeardownValue computes for the teardowns.

  `flushT` is the history of the flush of `Pkg05DerivedEffects06Flush.lean` in parts (traversals, and
  the user effects of each batch); `destroyT`, `suspendT` and `resumeT` are those of DestroyEffect,
  SuspendOwnedEffects and ResumeOwnedEffects called while no flush is in progress. The executable
  prints them. `flushT_sees` and `outside_sees` say what every read in them returned.

  Clause references: sec-flushbatch, sec-processbatch, sec-runusereffects, sec-teardownvalue,
  sec-teardown-view, sec-destroyeffect, sec-suspendownedeffects, sec-resumeownedeffects,
  reactivity.inv.teardown-view, reactivity.effect.teardown-current-values-outside-flush.
-/
import SvelteReactivity.Pkg07Reactivity02Log

namespace SvelteReactivity.Pkg07Reactivity02

open SvelteReactivity
open SvelteReactivity.TView (VSame tdw OInv)
open SvelteReactivity.Pkg05DerivedEffects06 (HE HRun Phase Sees EndsAs TH ReadsAs after lastW hist gen visitC
  userRunQ settled flushStart flushEnd flushDrop Anchor valueOf seenBefore seenDuring)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (Q : St V → List Nat)

/-! ### The states of a flush -/

theorem commitStart_known {st : St V} (h : Known g st) : Known g (TView.commitStart st) :=
  h.of g rfl (fun i e he => by cases he) (fun _ _ he => Or.inr he) rfl

theorem prune_known {st : St V} (h : Known g st) :
    Known g { st with tview := prune st.tview st.prev, held := [], mid := false } := by
  refine h.of g rfl (fun _ _ he => Or.inl he) (fun i e he => ?_) rfl
  have he : prune st.tview st.prev i = some e := he
  unfold prune at he
  split at he
  · rename_i a b h1 _
    split at he
    · cases he; exact Or.inr h1
    · cases he
  · cases he

theorem flushStart_known {st : St V} (h : Known g st) : Known g (flushStart st) :=
  h.of g rfl (fun _ _ he => Or.inl he) (fun _ _ he => Or.inl he) rfl

/-! ### The histories -/

/-- `visitC` with its history. -/
def visitCS (g0 : Nat → Nat) (st : St V) (e : Nat) : St V × List (HS V) :=
  if gen st e = g0 e then visitS g st e else (st, [])

theorem visitCS_both (g0 : Nat → Nat) (st : St V) (e : Nat) :
    (visitCS g g0 st e).1 = visitC g g0 st e ∧ SPath g st (visitCS g g0 st e).1 (visitCS g g0 st e).2 := by
  unfold visitCS visitC
  split
  · exact visitS_both g st e
  · exact ⟨rfl, SRun.refl g st⟩

/-- The history of a traversal (`pass`, step 5.c of sec-processbatch). -/
def passS (st : St V) : List (HS V) :=
  (foldLS (visitS g) (travList g) ({ st with sched := [], again := false }, [])).2

theorem passS_srun (st : St V) : SRun g st (passS g st) (pass g st) := by
  obtain ⟨h1, h2⟩ := visitsS_both g (travList g) { st with sched := [], again := false }
  rw [h1] at h2
  exact SRun.pre g h2 (fs g rfl rfl rfl rfl rfl)

/-- The history of the user effects of a batch (`commit`, step 9 of sec-processbatch). -/
def commitS (st : St V) : List (HS V) :=
  (foldLS (visitCS g (gen st)) (userRunQ g Q st) (TView.commitStart st, [])).2

theorem commitS_srun (st : St V) : SRun g (TView.commitStart st) (commitS g Q st)
    ((userRunQ g Q st).foldl (visitC g (gen st)) (TView.commitStart st)) := by
  have h1 := foldLS_fst (visitCS g (gen st)) (visitC g (gen st)) (userRunQ g Q st) (TView.commitStart st, [])
    (fun a x _ => (visitCS_both g (gen st) a x).1)
  have h2 := foldLS_srun g (visitCS g (gen st)) (TView.commitStart st) (userRunQ g Q st)
    (TView.commitStart st, []) (SRun.refl g _) (fun a x _ => (visitCS_both g (gen st) a x).2)
  rw [h1] at h2
  exact h2

/-- The history of a round (`step`, sec-processbatch), with the values that TeardownValue
  computes. -/
def stepT (st : St V) : List (Phase V) :=
  if (pass g st).exc = false ∧ (pass g st).again = false then
    [.trav (vals g (passS g st)), .commit (vals g (commitS g Q (pass g st)))]
  else [.trav (vals g (passS g st))]

/-- The history of the error of the round limit (`raise`, step 5.a of sec-processbatch): the teardowns
  that a boundary calls. -/
def raiseS (st : St V) : List (HS V) :=
  match st.sched.getLast? with
  | some e => (invokeBoundaryS g e { st with exc := true }).2
  | none => []

theorem raiseS_srun (st : St V) : SRun g st (raiseS g st) (Pkg05DerivedEffects06.raise g st) := by
  unfold raiseS Pkg05DerivedEffects06.raise
  cases he : st.sched.getLast? with
  | some e =>
    simp only
    obtain ⟨h1, h2⟩ := invokeBoundaryS_both g e { st with exc := true }
    rw [h1] at h2
    exact SRun.pre g h2 (fs g rfl rfl rfl rfl rfl)
  | none => exact SRun.ofSame g (fs g rfl rfl rfl rfl rfl)

/-- The history of the rounds after the limit (`overLoop`, step 5.a of sec-processbatch). -/
def overLoopT : Nat → St V → List (Phase V)
  | 0, _ => []
  | k + 1, st => if settled st then [] else
    if (Pkg05DerivedEffects06.raise g st).exc = true then [.trav (vals g (raiseS g st))] else
    .trav (vals g (raiseS g st)) :: (stepT g Q (Pkg05DerivedEffects06.raise g st) ++
      if (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st)).exc = true then []
      else overLoopT k (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st)))

/-- The history of the rounds of a flush (`flushLoop`, step 3 of sec-flushbatch). -/
def flushLoopT (k : Nat) : Nat → St V → List (Phase V)
  | 0, st => overLoopT g Q k st
  | n + 1, st => if settled st then [] else
    stepT g Q st ++ if (Pkg05DerivedEffects06.step g Q st).exc = true then []
      else flushLoopT k n (Pkg05DerivedEffects06.step g Q st)

/-- **The history of a flush** (`flush`, sec-flush), in parts: the reads of the teardowns with the
  values that TeardownValue computes in the states in which they are made, the writes of the
  teardowns, and the changing writes of the effect functions, in order. -/
def flushT (n k : Nat) (st : St V) : List (Phase V) := flushLoopT g Q k n (flushStart st)

/-! ### What the reads of a flush return -/

theorem EndsAs.append : ∀ (ps qs : List (Phase V)) (a c : Nat → V) (l : List (HE V)) (st st' : St V),
    EndsAs a c l ps st → (∀ a c l, TH a c l st → EndsAs a c l qs st') → EndsAs a c l (ps ++ qs) st'
  | [], _, _, _, _, _, _, h, hq => hq _ _ _ h
  | .trav _ :: ps, qs, a, c, _, st, st', h, hq => EndsAs.append ps qs a c _ st st' h hq
  | .commit _ :: ps, qs, _, _, _, st, st', h, hq => EndsAs.append ps qs _ _ _ st st' h hq

/-- The parts `ps` from a state with the anchor `a`, the values `c` and the history `l` since the batch
  started: every read is as `Sees` says, and the state at the end has the values that the history
  gives. -/
def Fine (a c : Nat → V) (l : List (HE V)) (ps : List (Phase V)) (st : St V) : Prop :=
  Sees g a c l ps ∧ EndsAs a c l ps st

theorem Fine.append {a c : Nat → V} {l : List (HE V)} {ps qs : List (Phase V)} {st st' : St V}
    (h : Fine g a c l ps st) (hq : ∀ a c l, TH a c l st → Fine g a c l qs st') :
    Fine g a c l (ps ++ qs) st' :=
  ⟨Sees.append g ps qs a c l st h.1 h.2 (fun a c l h => (hq a c l h).1),
    EndsAs.append ps qs a c l st st' h.2 (fun a c l h => (hq a c l h).2)⟩

variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

theorem stepT_fine {a c : Nat → V} {l : List (HE V)} {st : St V} (h : TH a c l st) (hk : Known g st) :
    Fine g a c l (stepT g Q st) (Pkg05DerivedEffects06.step g Q st) ∧
    Known g (Pkg05DerivedEffects06.step g Q st) := by
  obtain ⟨r1, k1⟩ := (passS_srun g st).hrun g hgr hrm hk
  obtain ⟨h1, h2⟩ := Pkg05DerivedEffects06.trav_reads g h r1
  unfold stepT Pkg05DerivedEffects06.step
  by_cases hc : (pass g st).exc = false ∧ (pass g st).again = false
  · obtain ⟨r2, k2⟩ := (commitS_srun g Q (pass g st)).hrun g hgr hrm (commitStart_known g k1)
    obtain ⟨h3, h4⟩ := Pkg05DerivedEffects06.commit_reads g h1 r2
    rw [ite_eq_left hc]
    simp only [hc.1, hc.2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨⟨h2, h4, trivial⟩, h3⟩, prune_known g k2⟩
  · rw [ite_eq_right hc]
    dsimp only
    split
    · exact ⟨⟨⟨h2, trivial⟩, h1⟩, k1⟩
    · split
      · exact ⟨⟨⟨h2, trivial⟩, TH.same g h1 ⟨rfl, rfl, rfl, rfl⟩⟩,
          (fs g rfl rfl rfl rfl rfl).2 hgr hrm k1⟩
      · rename_i a b; exact absurd ⟨by simpa using a, by simpa using b⟩ hc

theorem raise_known {st : St V} (hk : Known g st) : Known g (Pkg05DerivedEffects06.raise g st) :=
  ((raiseS_srun g st).hrun g hgr hrm hk).2

theorem overLoopT_fine : ∀ (k : Nat) (a c : Nat → V) (l : List (HE V)) (st : St V), TH a c l st → Known g st →
    Fine g a c l (overLoopT g Q k st) (Pkg05DerivedEffects06.overLoop g Q k st).state
  | 0, _, _, _, _, h, _ => by
    unfold overLoopT Pkg05DerivedEffects06.overLoop
    split
    · exact ⟨trivial, h⟩
    · exact ⟨trivial, TH.same g h ⟨rfl, rfl, rfl, rfl⟩⟩
  | k + 1, a, c, l, st, h, hk => by
    obtain ⟨r1, k1⟩ := (raiseS_srun g st).hrun g hgr hrm hk
    obtain ⟨h1, h2⟩ := Pkg05DerivedEffects06.trav_reads g h r1
    unfold overLoopT Pkg05DerivedEffects06.overLoop
    split
    · exact ⟨trivial, h⟩
    · dsimp only
      split
      · exact ⟨⟨h2, trivial⟩, h1⟩
      · obtain ⟨h3, k3⟩ := stepT_fine g Q hgr hrm h1 k1
        have h4 : Fine g a c (l ++ vals g (raiseS g st))
            (stepT g Q (Pkg05DerivedEffects06.raise g st) ++
              if (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st)).exc = true then []
              else overLoopT g Q k (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st)))
            (if (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st)).exc = true then
              Pkg05DerivedEffects06.Outcome.error (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st))
              else Pkg05DerivedEffects06.overLoop g Q k
                (Pkg05DerivedEffects06.step g Q (Pkg05DerivedEffects06.raise g st))).state := by
          refine Fine.append g h3 (fun a c l h => ?_)
          split
          · exact ⟨trivial, h⟩
          · exact overLoopT_fine k a c l _ h k3
        exact ⟨⟨h2, h4.1⟩, h4.2⟩

theorem flushLoopT_fine (k : Nat) : ∀ (n : Nat) (a c : Nat → V) (l : List (HE V)) (st : St V), TH a c l st →
    Known g st → Fine g a c l (flushLoopT g Q k n st) (Pkg05DerivedEffects06.flushLoop g Q k n st).state
  | 0, a, c, l, st, h, hk => overLoopT_fine g Q hgr hrm k a c l st h hk
  | n + 1, a, c, l, st, h, hk => by
    unfold flushLoopT Pkg05DerivedEffects06.flushLoop
    split
    · exact ⟨trivial, h⟩
    · obtain ⟨h3, k3⟩ := stepT_fine g Q hgr hrm h hk
      refine Fine.append g h3 (fun a c l h => ?_)
      dsimp only
      split
      · exact ⟨trivial, h⟩
      · exact flushLoopT_fine k n a c l _ h k3

/-! ### Reachable states -/

theorem inFlush_known {st0 st : St V} (h : Pkg05DerivedEffects06.InFlush g Q st0 st) (h0 : Known g st0) : Known g st := by
  induction h with
  | start => exact h0
  | @step s _ _ ih =>
    -- the round keeps the invariant whatever its history was
    obtain ⟨_, k1⟩ := (passS_srun g s).hrun g hgr hrm ih
    unfold Pkg05DerivedEffects06.step
    dsimp only
    split
    · exact k1
    · split
      · exact (fs g rfl rfl rfl rfl rfl).2 hgr hrm k1
      · exact prune_known g ((commitS_srun g Q (pass g s)).hrun g hgr hrm (commitStart_known g k1)).2
  | raise _ _ ih => exact raise_known g hgr hrm ih
  | stop _ _ ih => exact (fs g rfl rfl rfl rfl rfl).2 hgr hrm ih

omit hgr hrm in
theorem pauseRec_fs : ∀ (n e : Nat) (st : St V), g.nEff - e = n → FSame g st (pauseRec g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [pauseRec_eq]
  refine FSame.trans g (b := { st with inert := fset st.inert e true }) (fs g rfl rfl rfl rfl rfl) ?_
  refine foldl_induct (I := fun a => FSame g _ a) _ _ (fs g rfl rfl rfl rfl rfl) (fun a c hc ha => ha.trans g ?_)
  split
  · exact fs g rfl rfl rfl rfl rfl
  · have := (mem_children g).mp hc
    exact ih (g.nEff - c) (by omega) c a rfl

omit hgr hrm in
theorem resumeRec_fs (top : Nat) : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    FSame g st (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact fs g rfl rfl rfl rfl rfl
  · refine foldl_induct (I := fun a => FSame g st a) _ _ ?_ (fun a c hc ha => ha.trans g ?_)
    · split
      · split <;> exact fs g rfl rfl rfl rfl rfl
      · exact fs g rfl rfl rfl rfl rfl
    · have := (mem_children g).mp hc
      exact ih (g.nEff - c) (by omega) c a rfl

/-! ### Outside a flush -/

/-- DestroyEffect called while no flush is in progress (`destroyTop`: `$effect.root` cleanup,
  `unmount`, sec-destroyeffect), with its history. -/
def destroyTopS (e : Nat) (st : St V) : St V × List (HS V) :=
  if st.dead e = true then (st, []) else destroyS g e st

omit hgr hrm in
theorem destroyTopS_both (e : Nat) (st : St V) :
    (destroyTopS g e st).1 = destroyTop g e st ∧ SPath g st (destroyTopS g e st).1 (destroyTopS g e st).2 := by
  unfold destroyTopS destroyTop
  split
  · exact ⟨rfl, SRun.refl g st⟩
  · exact ⟨destroyS_fst g _ e st rfl, destroyS_srun g _ e st rfl⟩

/-- SuspendOwnedEffects (sec-suspendownedeffects) with its history. -/
def suspendS (e : Nat) (st : St V) : St V × List (HS V) :=
  if st.dead e = true then (st, []) else
  match st.td e with
  | none => (st, [])
  | some p =>
    let r1 := runTdS g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] }
    let st1 := r1.1
    let deps' := if g.variant = .keepDeps then st1.effDeps else fset st1.effDeps e []
    let st2 : St V := { st1 with
      ds := linkEff g e (sigs (st1.effDeps e)) [] st1.ds
      effDeps := deps'
      susp := fset st1.susp e true
      kidsGen := fset st1.kidsGen e (st1.kidsGen e + 1) }
    ((destroyKidsS g (fun c => decide (g.kind c ≠ .root)) e st2).1,
      r1.2 ++ (destroyKidsS g (fun c => decide (g.kind c ≠ .root)) e st2).2)

omit hgr hrm in
theorem suspendS_both (e : Nat) (st : St V) :
    (suspendS g e st).1 = suspend g e st ∧ SPath g st (suspendS g e st).1 (suspendS g e st).2 := by
  unfold suspendS suspend
  split
  · exact ⟨rfl, SRun.refl g st⟩
  · cases st.td e with
    | none => exact ⟨rfl, SRun.refl g st⟩
    | some p =>
      dsimp only
      refine ⟨by rw [destroyKidsS_fst, runTdS_fst], ?_⟩
      exact SRun.pre g ((runTdS_srun g p _).trans g (SRun.pre g (destroyKidsS_srun g _ e _)
        (link_fs g rfl rfl rfl rfl rfl))) (fs g rfl rfl rfl rfl rfl)

/-- ResumeOwnedEffects (sec-resumeownedeffects) with its history. -/
def resumeOwnedS (e : Nat) (st : St V) : St V × List (HS V) :=
  if st.susp e = true ∧ st.dead e = false ∧ e < g.nEff then
    let r := runEffectS g e st
    ({ r.1 with susp := fset r.1.susp e false, held := st.held.filter (· ≠ e), exc := false }, r.2)
  else (st, [])

omit hgr hrm in
theorem resumeOwnedS_both (e : Nat) (st : St V) :
    (resumeOwnedS g e st).1 = resumeOwned g e st ∧
    SPath g st (resumeOwnedS g e st).1 (resumeOwnedS g e st).2 := by
  unfold resumeOwnedS resumeOwned
  split
  · dsimp only
    have h := runEffectS_both g _ e st rfl
    exact ⟨by rw [h.1], SRun.post g h.2 (fs g rfl rfl rfl rfl rfl)⟩
  · exact ⟨rfl, SRun.refl g st⟩

/-- **The invariant holds in every reachable state** (sec-newversion). -/
theorem anchor_known {st : St V} {a : Nat → V} (h : Anchor g st a) : Known g st := by
  induction h with
  | init vals => exact init_known g vals
  | set i v _ ih => exact set_known g ih i v
  | get s _ ih => exact get_known g hgr hrm ih s
  | @flush st a Q n k _ ih =>
    obtain ⟨s, hs, ⟨h1, _⟩ | h1⟩ := Pkg05DerivedEffects06.flush_state g Q n k st <;> rw [h1] <;>
      exact (inFlush_known g Q hgr hrm hs (flushStart_known g ih)).of g rfl (fun _ _ he => by cases he)
        (fun _ _ he => Or.inr he) rfl
  | @destroy st a e _ ih =>
    obtain ⟨h1, h2⟩ := destroyTopS_both g e st
    rw [← h1]; exact (SRun.hrun g h2 hgr hrm ih).2
  | @createTop st a e _ ih =>
    unfold createTop
    split
    · exact (fs g rfl rfl rfl rfl rfl).2 hgr hrm ih
    · exact ih
  | @pause st a e _ ih =>
    unfold pause
    split
    · exact ih
    · exact ((fs g rfl rfl rfl rfl rfl).trans g (pauseRec_fs g _ e _ rfl)).2 hgr hrm ih
  | @resume st a e _ ih =>
    exact ((fs g rfl rfl rfl rfl rfl).trans g (resumeRec_fs g e _ e _ rfl)).2 hgr hrm ih
  | @suspend st a e _ ih =>
    obtain ⟨h1, h2⟩ := suspendS_both g e st
    rw [← h1]; exact (SRun.hrun g h2 hgr hrm ih).2
  | @resumeOwned st a e _ ih =>
    obtain ⟨h1, h2⟩ := resumeOwnedS_both g e st
    rw [← h1]; exact (SRun.hrun g h2 hgr hrm ih).2

omit hgr hrm in
theorem flush_state_val (n k : Nat) (st : St V) :
    (Pkg05DerivedEffects06.flush g Q n k st).state.src.val =
      (Pkg05DerivedEffects06.flushLoop g Q k n (flushStart st)).state.src.val := by
  unfold Pkg05DerivedEffects06.flush
  cases Pkg05DerivedEffects06.flushLoop g Q k n (flushStart st) <;> rfl

omit hgr hrm in
theorem EndsAs.val {a c : Nat → V} : ∀ {ps : List (Phase V)} {l : List (HE V)} {st : St V},
    EndsAs a c l ps st → st.src.val = after c (l ++ hist ps)
  | [], l, st, h => by simp only [hist, List.append_nil]; exact h.val
  | .trav _ :: _, _, _, h => by simp only [hist]; rw [← List.append_assoc]; exact EndsAs.val h
  | .commit _ :: _, _, _, h => by
    simp only [hist]
    rw [← Pkg05DerivedEffects06.after_after]
    exact EndsAs.val (a := after _ _) (c := after _ _) h

/-- **The reads of the teardowns of a flush** (reactivity.inv.teardown-view), as a condition on its
  history (`Sees`), for every flush from every reachable state, and the values of the sources at its
  end. `a` are the values that the sources had before the writes made since the last flush. -/
theorem flushT_sees {st : St V} {a : Nat → V} (h : Anchor g st a) (n k : Nat) :
    Sees g a st.src.val [] (flushT g Q n k st) ∧
    (Pkg05DerivedEffects06.flush g Q n k st).state.src.val = after st.src.val (hist (flushT g Q n k st)) := by
  have hi := h.inv
  have hk := flushStart_known g (anchor_known g hgr hrm h)
  have h0 : TH a st.src.val [] (flushStart st) := by
    refine ⟨⟨rfl, ⟨hi.2.pnone, hi.2.psome⟩, fun i => ?_, fun _ _ he => by simp at he⟩, ?_⟩
    · simp only [lastW, Bool.false_eq_true, ↓reduceIte, flushStart]
      cases st.prev i <;> simp
    · funext i; simp [after, lastW, flushStart]
  have hf := flushLoopT_fine g Q hgr hrm k n a st.src.val [] _ h0 hk
  refine ⟨hf.1, ?_⟩
  rw [flush_state_val]
  exact EndsAs.val hf.2

omit hgr hrm in
/-- The reads of a history that starts while no flush is in progress return the current values. -/
theorem HRun.now {st st' : St V} {l : List (HE V)} (h : HRun g st l st') : ∀ (c : Nat → V) (l0 : List (HE V)),
    st.flushing = false → st.src.val = after c l0 → ReadsAs g (fun A => after c (l0 ++ A)) l := by
  induction h with
  | nil st => intro c l0 _ _ A s v B e; simp at e
  | frame hv _ ih => intro c l0 hf hc; exact ih c l0 (by rw [hv.2.2.2]; exact hf) (by rw [hv.1]; exact hc)
  | @rd x z l s _ ih =>
    intro c l0 hf hc A s' v B e
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, HE.rd.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, _⟩ := e
      refine Pkg05DerivedEffects06.valueOf_view g x _ (fun i => ?_) s
      simp only [viewSrc, hf, ↓reduceIte, List.append_nil, hc]
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := ih c (l0 ++ [.rd s (viewVal g x s)]) hf (by
        rw [hc]; funext i; simp only [after, Pkg05DerivedEffects06.lastW_snoc_rd]) A s' v B e
      simpa using this
  | @tw x z l i w _ ih =>
    intro c l0 hf hc A s' v B e
    cases A with
    | nil => simp at e
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := ih c (l0 ++ [.tw i ((tdw g x i w).src.val i)])
        (by show (set g x i w).flushing = false; rw [TView.set_flushing]; exact hf) (by
        funext j
        simp only [after, Pkg05DerivedEffects06.lastW_snoc_tw]
        by_cases hj : j = i
        · subst hj; simp
        · rw [ite_eq_right hj]
          have h1 : (tdw g x i w).src.val j = x.src.val j := (set_ds g x i w).2.2.2.2.2.2.2 j hj
          rw [h1, hc]; rfl) A s' v B e
      simpa using this
  | @uw x z l i w hv _ ih =>
    intro c l0 hf hc A s' v B e
    cases A with
    | nil => simp at e
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := ih c (l0 ++ [.uw i w])
        (by rw [TView.set_flushing]; exact hf) (by
        funext j
        simp only [after, Pkg05DerivedEffects06.lastW_snoc_uw]
        rw [(TView.set_fields g x i w hv).1]
        by_cases hj : j = i
        · subst hj; simp
        · rw [ite_eq_right hj, fset_ne _ _ hj, hc]; rfl) A s' v B e
      simpa using this

/-- The reads of the teardowns of an operation outside a flush, in a reachable state: `after` are the
  values that the sources have at the time of the read. -/
theorem outside_sees {st st' : St V} {a : Nat → V} {l : List (HS V)} (h : Anchor g st a) (hl : SRun g st l st') :
    ReadsAs g (after st.src.val) (vals g l) ∧ st'.src.val = after st.src.val (vals g l) := by
  obtain ⟨h1, _⟩ := hl.hrun g hgr hrm (anchor_known g hgr hrm h)
  have h2 := HRun.now g h1 st.src.val [] h.inv.1 (by funext i; simp [after, lastW])
  have h3 := Pkg05DerivedEffects06.HRun.val g h1 st.src.val [] (by funext i; simp [after, lastW])
  simp only [List.nil_append] at h2 h3
  exact ⟨h2, h3⟩

end

end SvelteReactivity.Pkg07Reactivity02
