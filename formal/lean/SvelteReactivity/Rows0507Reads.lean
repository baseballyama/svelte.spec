/-
  Annex D.1, the teardown view of a flush with several batches (sec-annex-d-lean-rows-05-07): the
  reads of teardowns, logged.

  `Rows0507View.lean` states what the teardown view (`viewSrc`, `viewVal`, sec-teardownvalue) is at
  every state that the elementary steps (`VSteps`) of an operation reach. This file closes the gap
  between those states and the teardowns: it defines a read-logging copy of each operation of the
  base machine that can call a teardown (`runTdL`, `runTeardownL`, `destroyL`, `runEffectL`,
  `passL`, `commitL`, `stepL`, `flushLoopL`, `flushL`, `destroyTopL`, `suspendL`, `resumeOwnedL`).
  Each copy follows the definition of `Lifecycle.lean` line by line and also returns the list of
  the reads that the teardowns made (the signal, and the value that Get returned, step 4 of
  sec-runteardown, sec-teardownvalue). Two kinds of theorems connect them:

  * `*L_fst`: the state of the copy is the state of the operation of `Lifecycle.lean`, so the log is
    the log of the base machine itself, not of another machine;
  * `*L_rpath` (`RPath`): every logged read happened at a state reached from the start of the
    operation by elementary steps, and its value is `viewVal` at that state.

  `tinv_reads` and `commit_reads` then give the value of every read of a traversal of a batch and
  of the user effects of a batch, and `outside_reads` that of every read of a teardown called
  outside a flush.

  Clause references: sec-runteardown, sec-teardownvalue, sec-teardown-view, sec-teardownwrite,
  sec-recordpreviousvalue, sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect,
  sec-createeffect, sec-handleerror, sec-invokeerrorboundary, sec-traverseeffecttree,
  sec-runusereffects, sec-processbatch, sec-flushbatch, sec-flush, sec-suspendownedeffects,
  sec-resumeownedeffects, reactivity.inv.teardown-view, reactivity.effect.teardown-previous-values,
  reactivity.effect.teardown-own-writes, reactivity.effect.teardown-current-values-outside-flush.
-/
import SvelteReactivity.Rows0507View

namespace SvelteReactivity.TView

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-! ### Logs of reads and folds -/

/-- A fold of an operation that logs reads (the folds over the children in sec-destroyeffectchildren,
  sec-runeffect, and over the effects in sec-traverseeffecttree and sec-runusereffects): the state
  is threaded as in `List.foldl`, the logs are concatenated in order. -/
def foldLA {α : Type} (f : St V → α → St V × List (Sig × V)) (l : List α)
    (acc : St V × List (Sig × V)) : St V × List (Sig × V) :=
  l.foldl (fun acc x => ((f acc.1 x).1, acc.2 ++ (f acc.1 x).2)) acc

theorem foldLA_fst {α : Type} (f : St V → α → St V × List (Sig × V)) (f0 : St V → α → St V) :
    ∀ (l : List α) (acc : St V × List (Sig × V)), (∀ a x, x ∈ l → (f a x).1 = f0 a x) →
      (foldLA f l acc).1 = l.foldl f0 acc.1
  | [], _, _ => rfl
  | x :: l, acc, hf => by
    simp only [foldLA, List.foldl_cons] at *
    rw [← hf acc.1 x (by simp)]
    exact foldLA_fst f f0 l _ (fun a y hy => hf a y (by simp [hy]))

/-- Every read in `l` happened at a state reached from `st` by elementary steps (from the ghost
  `W` at `st`), and its value is what the teardown view gave there (sec-teardownvalue); `st'` is
  reached from `st` too. -/
def RPath (st st' : St V) (l : List (Sig × V)) : Prop :=
  ∀ W, ∃ W', VSteps g (st, W) (st', W') ∧
    ∀ x ∈ l, ∃ st'' W'', VSteps g (st, W) (st'', W'') ∧ x.2 = viewVal g st'' x.1

theorem RPath.ofPath {st st' : St V} (h : Path g st st') : RPath g st st' [] := by
  intro W
  obtain ⟨W', hs⟩ := h W
  exact ⟨W', hs, fun _ hx => by simp at hx⟩

theorem RPath.refl (st : St V) : RPath g st st [] := RPath.ofPath g (Path.refl g st)

theorem RPath.trans {a b c : St V} {l1 l2 : List (Sig × V)} (h1 : RPath g a b l1)
    (h2 : RPath g b c l2) : RPath g a c (l1 ++ l2) := by
  intro W
  obtain ⟨W1, p1, r1⟩ := h1 W
  obtain ⟨W2, p2, r2⟩ := h2 W1
  refine ⟨W2, p1.trans g p2, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact r1 x hx
  · obtain ⟨st'', W'', p, e⟩ := r2 x hx
    exact ⟨st'', W'', p1.trans g p, e⟩

theorem RPath.pre {a b c : St V} {l : List (Sig × V)} (p : RPath g b c l) (h : VSame a b) :
    RPath g a c l := by
  have := (RPath.ofPath g (Path.frame g h)).trans g p
  simpa using this

theorem RPath.post {a b c : St V} {l : List (Sig × V)} (p : RPath g a b l) (h : VSame b c) :
    RPath g a c l := by
  have := p.trans g (RPath.ofPath g (Path.frame g h))
  simpa using this

theorem foldLA_rpath {α : Type} (f : St V → α → St V × List (Sig × V)) (st : St V) :
    ∀ (l : List α) (acc : St V × List (Sig × V)), RPath g st acc.1 acc.2 →
      (∀ a x, x ∈ l → RPath g a (f a x).1 (f a x).2) →
      RPath g st (foldLA f l acc).1 (foldLA f l acc).2
  | [], _, h, _ => h
  | x :: l, acc, h, hf => by
    simp only [foldLA, List.foldl_cons] at *
    exact foldLA_rpath f st l _ (h.trans g (hf acc.1 x (by simp)))
      (fun a y hy => hf a y (by simp [hy]))

/-! ### Teardowns -/

/-- `runTd` (sec-runteardown, step 4) with the log of its reads: each read is the signal and the
  value that the teardown view gives at that point (sec-teardownvalue), which is what `runTd`
  passes to the continuation. -/
def runTdL : Eff V → St V → St V × List (Sig × V)
  | .done, st => (st, [])
  | .read s k, st => ((runTdL (k (viewVal g st s)) st).1, (s, viewVal g st s) :: (runTdL (k (viewVal g st s)) st).2)
  | .readU s k, st => ((runTdL (k (viewVal g st s)) st).1, (s, viewVal g st s) :: (runTdL (k (viewVal g st s)) st).2)
  | .write i v next, st => runTdL next (tdw g st i v)
  | .throw, st => (st, [])

theorem runTdL_fst : ∀ (p : Eff V) (st : St V), (runTdL g p st).1 = runTd g p st
  | .done, _ => rfl
  | .throw, _ => rfl
  | .read _ k, st => by simp only [runTdL, runTd]; exact runTdL_fst _ st
  | .readU _ k, st => by simp only [runTdL, runTd]; exact runTdL_fst _ st
  | .write i v next, st => by simp only [runTdL, runTd]; exact runTdL_fst next _

theorem runTdL_rpath : ∀ (p : Eff V) (st : St V), RPath g st (runTdL g p st).1 (runTdL g p st).2
  | .done, st => RPath.refl g st
  | .throw, st => RPath.refl g st
  | .read s k, st => by
    simp only [runTdL]
    intro W
    obtain ⟨W', hs, hr⟩ := runTdL_rpath (k (viewVal g st s)) st W
    refine ⟨W', hs, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨st, W, .refl _, rfl⟩
    · exact hr x hx
  | .readU s k, st => by
    simp only [runTdL]
    intro W
    obtain ⟨W', hs, hr⟩ := runTdL_rpath (k (viewVal g st s)) st W
    refine ⟨W', hs, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨st, W, .refl _, rfl⟩
    · exact hr x hx
  | .write i v next, st => by
    simp only [runTdL]
    have := (RPath.ofPath g (Path.tdw g st i v)).trans g (runTdL_rpath next (tdw g st i v))
    simpa using this

/-- RunTeardown (sec-runteardown) with the log of the reads of the teardown. -/
def runTeardownL (d : Bool) (e : Nat) (st : St V) : St V × List (Sig × V) :=
  match st.td e with
  | none => (st, [])
  | some p => runTdL g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }

theorem runTeardownL_fst (d : Bool) (e : Nat) (st : St V) :
    (runTeardownL g d e st).1 = runTeardown g d e st := by
  unfold runTeardownL runTeardown
  cases st.td e with
  | none => rfl
  | some p => exact runTdL_fst g _ _

theorem runTeardownL_rpath (d : Bool) (e : Nat) (st : St V) :
    RPath g st (runTeardownL g d e st).1 (runTeardownL g d e st).2 := by
  unfold runTeardownL
  cases st.td e with
  | none => exact RPath.refl g st
  | some p => exact RPath.pre g (runTdL_rpath g _ _) ⟨rfl, rfl, rfl, rfl⟩

/-! ### Destroying effects -/

/-- `destroyTail` (steps 3 to 6 of sec-destroyeffect) with the log of the reads of the teardown. -/
def destroyTailL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  let r := runTeardownL g true e
    { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true }
  ({ r.1 with ev := r.1.ev ++ [.destroy e], kidsGen := fset r.1.kidsGen e (r.1.kidsGen e + 1) }, r.2)

theorem destroyTailL_fst (e : Nat) (st : St V) : (destroyTailL g e st).1 = destroyTail g e st := by
  unfold destroyTailL destroyTail
  dsimp only
  rw [runTeardownL_fst]

theorem destroyTailL_rpath (e : Nat) (st : St V) :
    RPath g st (destroyTailL g e st).1 (destroyTailL g e st).2 := by
  unfold destroyTailL
  dsimp only
  exact RPath.post g (RPath.pre g (runTeardownL_rpath g true e _) ⟨rfl, rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl, rfl⟩

/-- DestroyEffect (sec-destroyeffect) with the log of the reads of the teardowns it calls,
  its descendants' first (step 2, sec-destroyeffectchildren). -/
def destroyL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  let r := foldLA (fun a (x : {c // c ∈ children g e}) =>
    if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyL x.1 a else (a, []))
    (children g e).attach (st, [])
  ((destroyTailL g e r.1).1, r.2 ++ (destroyTailL g e r.1).2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem destroyL_eq (e : Nat) (st : St V) : destroyL g e st =
    (let r := foldLA (fun a (x : {c // c ∈ children g e}) =>
      if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyL g x.1 a else (a, []))
      (children g e).attach (st, [])
    ((destroyTailL g e r.1).1, r.2 ++ (destroyTailL g e r.1).2)) := by
  rw [destroyL]

theorem destroyL_fst : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (destroyL g e st).1 = destroy g e st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyL_eq, destroy_eq]
  dsimp only
  rw [destroyTailL_fst]
  congr 1
  rw [foldLA_fst _ (fun a (x : {c // c ∈ children g e}) =>
    if a.dead x.1 = false ∧ decide (g.kind x.1 ≠ .root) = true then destroy g x.1 a else a)]
  · unfold destroyKids
    apply foldl_congr_map (φ := fun x => x.1)
    · simp
    · intro a x; rfl
  · intro a x _
    have := (mem_children g).mp x.2
    split <;> split
    · exact ih (g.nEff - x.1) (by omega) x.1 a rfl
    · simp_all
    · simp_all
    · rfl

theorem destroyL_rpath : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    RPath g st (destroyL g e st).1 (destroyL g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyL_eq]
  dsimp only
  refine RPath.trans g ?_ (destroyTailL_rpath g e _)
  refine foldLA_rpath g _ st _ (st, []) (RPath.refl g st) (fun a x _ => ?_)
  have := (mem_children g).mp x.2
  split
  · exact ih (g.nEff - x.1) (by omega) x.1 a rfl
  · exact RPath.refl g a

/-- `destroyKids` (sec-destroyeffectchildren, step 3 of sec-runeffect) with the log of the reads. -/
def destroyKidsL (P : Nat → Bool) (e : Nat) (st : St V) : St V × List (Sig × V) :=
  foldLA (fun a c => if a.dead c = false ∧ P c = true then destroyL g c a else (a, []))
    (children g e) (st, [])

theorem destroyKidsL_fst (P : Nat → Bool) (e : Nat) (st : St V) :
    (destroyKidsL g P e st).1 = destroyKids g P e st := by
  unfold destroyKidsL destroyKids
  apply foldLA_fst
  intro a c _
  split
  · exact destroyL_fst g _ c a rfl
  · rfl

theorem destroyKidsL_rpath (P : Nat → Bool) (e : Nat) (st : St V) :
    RPath g st (destroyKidsL g P e st).1 (destroyKidsL g P e st).2 := by
  unfold destroyKidsL
  refine foldLA_rpath g _ st _ (st, []) (RPath.refl g st) (fun a c _ => ?_)
  split
  · exact destroyL_rpath g _ c a rfl
  · exact RPath.refl g a

/-! ### Creating and running effects -/

/-- `createStep` (sec-createeffect) with the log of the reads of the run of the child. -/
def createStepL (run : St V → St V × List (Sig × V)) (c : Nat) (st : St V) :
    St V × List (Sig × V) :=
  if st.dead c = true then
    if g.kind c = .user then ({ fresh c st with sched := (fresh c st).sched ++ [c] }, [])
    else run (fresh c st)
  else (st, [])

/-- `runBody` (steps 3 to 8 of sec-runeffect) with the log of the reads of the teardowns it calls:
  those of the destroyed children (step 3) and that of the effect (step 4). The function of the
  effect (`runEff`) calls no teardown. -/
def runBodyL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  let r1 := destroyKidsL g (destroyable g e) e st
  let r2 := runTeardownL g false e r1.1
  let st3 := runEff g e r2.1
  let tdn := if st3.exc = true then none else g.teardown e (st3.effDeps e)
  ({ st3 with td := fset st3.td e tdn, ev := st3.ev ++ [.run e tdn.isSome],
              kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) }, r1.2 ++ r2.2)

theorem runBodyL_fst (e : Nat) (st : St V) : (runBodyL g e st).1 = runBody g e st := by
  unfold runBodyL runBody
  dsimp only
  rw [destroyKidsL_fst, runTeardownL_fst]

theorem runBodyL_rpath (e : Nat) (st : St V) :
    RPath g st (runBodyL g e st).1 (runBodyL g e st).2 := by
  unfold runBodyL
  dsimp only
  have h := ((destroyKidsL_rpath g (destroyable g e) e st).trans g
    (runTeardownL_rpath g false e _)).trans g (RPath.ofPath g (runEff_path g e _))
  simp only [List.append_nil] at h
  exact RPath.post g h ⟨rfl, rfl, rfl, rfl⟩

/-- The boundary search (step 2 of sec-invokeerrorboundary) with the log of the reads of the
  teardowns of the content that the boundary destroys. -/
def boundaryUpL (a : Nat) (st : St V) : St V × List (Sig × V) :=
  if g.boundary a = true ∧ st.dead a = false then
    if st.effRan a = true then
      destroyKidsL g (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
    else (st, [])
  else match g.parent a with
    | none => (st, [])
    | some p =>
      if _hp : p < a then
        if g.kind a = .root ∧ st.born a p ≠ st.kidsGen p then (st, []) else boundaryUpL p st
      else (st, [])
termination_by a

theorem boundaryUpL_both : ∀ (a : Nat) (st : St V),
    (boundaryUpL g a st).1 = boundaryUp g a st ∧
    RPath g st (boundaryUpL g a st).1 (boundaryUpL g a st).2 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUpL, boundaryUp]
  split
  · split
    · exact ⟨destroyKidsL_fst g _ a _,
        RPath.pre g (destroyKidsL_rpath g _ a _) ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, RPath.refl g st⟩
  · cases g.parent a with
    | none => exact ⟨rfl, RPath.refl g st⟩
    | some p =>
      dsimp only
      split
      · rename_i hp
        split
        · exact ⟨rfl, RPath.refl g st⟩
        · exact ih p hp st
      · exact ⟨rfl, RPath.refl g st⟩

/-- InvokeErrorBoundary (sec-invokeerrorboundary) with the log of the reads. -/
def invokeBoundaryL (a : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.dead a = true then ({ st with exc := false }, []) else boundaryUpL g a st

theorem invokeBoundaryL_both (a : Nat) (st : St V) :
    (invokeBoundaryL g a st).1 = invokeBoundary g a st ∧
    RPath g st (invokeBoundaryL g a st).1 (invokeBoundaryL g a st).2 := by
  unfold invokeBoundaryL invokeBoundary
  split
  · exact ⟨rfl, RPath.ofPath g (Path.frame g ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact boundaryUpL_both g a st

/-- HandleError (sec-handleerror) with the log of the reads. -/
def handleErrorL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.effRan e = false ∧ g.kind e ≠ .user then
    let r1 := destroyL g e { st with exc := false }
    match g.parent e with
    | none => ({ r1.1 with exc := true }, r1.2)
    | some p =>
      ((invokeBoundaryL g p { r1.1 with exc := true }).1,
        r1.2 ++ (invokeBoundaryL g p { r1.1 with exc := true }).2)
  else invokeBoundaryL g e st

theorem handleErrorL_both (e : Nat) (st : St V) :
    (handleErrorL g e st).1 = handleError g e st ∧
    RPath g st (handleErrorL g e st).1 (handleErrorL g e st).2 := by
  unfold handleErrorL handleError
  split
  · dsimp only
    have h1 := RPath.pre g (destroyL_rpath g _ e { st with exc := false } rfl)
      (a := st) ⟨rfl, rfl, rfl, rfl⟩
    have f1 := destroyL_fst g _ e { st with exc := false } rfl
    generalize destroyL g e { st with exc := false } = r at h1 f1 ⊢
    obtain ⟨s1, l1⟩ := r
    dsimp only at h1 f1 ⊢
    rw [← f1]
    cases g.parent e with
    | none =>
      refine ⟨rfl, ?_⟩
      simpa using h1.trans g (RPath.ofPath g (Path.frame g (a := s1) (b := { s1 with exc := true })
        ⟨rfl, rfl, rfl, rfl⟩))
    | some p =>
      dsimp only
      refine ⟨(invokeBoundaryL_both g p _).1, ?_⟩
      have := h1.trans g ((RPath.ofPath g (Path.frame g (a := s1) (b := { s1 with exc := true })
        ⟨rfl, rfl, rfl, rfl⟩)).trans g (invokeBoundaryL_both g p _).2)
      simpa using this
  · exact invokeBoundaryL_both g e st

/-- RunEffect (sec-runeffect) of `e`, with the children that its run creates (sec-createeffect),
  and the log of the reads of every teardown called meanwhile. -/
def runEffectL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.dead e = true then (st, []) else
  let r1 := runBodyL g e st
  if r1.1.exc = true then ((handleErrorL g e r1.1).1, r1.2 ++ (handleErrorL g e r1.1).2) else
  let r2 := foldLA (fun a (x : {c // c ∈ children g e}) =>
    if a.exc = false ∧ a.dead e = false then createStepL g (runEffectL x.1) x.1 a else (a, []))
    (children g e).attach (r1.1, [])
  (r2.1, r1.2 ++ r2.2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem runEffectL_eq (e : Nat) (st : St V) : runEffectL g e st =
    (if st.dead e = true then (st, []) else
    let r1 := runBodyL g e st
    if r1.1.exc = true then ((handleErrorL g e r1.1).1, r1.2 ++ (handleErrorL g e r1.1).2) else
    let r2 := foldLA (fun a (x : {c // c ∈ children g e}) =>
      if a.exc = false ∧ a.dead e = false then createStepL g (runEffectL g x.1) x.1 a else (a, []))
      (children g e).attach (r1.1, [])
    (r2.1, r1.2 ++ r2.2)) := by
  rw [runEffectL]

theorem runEffectL_both : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (runEffectL g e st).1 = runEffect g e st ∧
    RPath g st (runEffectL g e st).1 (runEffectL g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [runEffectL_eq, runEffect_eq]
  by_cases hd : st.dead e = true
  · simp only [hd, ↓reduceIte, true_and]; exact RPath.refl g st
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rw [← runBodyL_fst g e st]
    by_cases hx : (runBodyL g e st).1.exc = true
    · simp only [hx, ↓reduceIte]
      exact ⟨(handleErrorL_both g e _).1,
        (runBodyL_rpath g e st).trans g (handleErrorL_both g e _).2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      -- each child: the logged creation is the creation, and it is a logged path
      have hc : ∀ (a : St V) (x : {c // c ∈ children g e}),
          (createStepL g (runEffectL g x.1) x.1 a).1 = createStep g (runEffect g x.1) x.1 a ∧
          RPath g a (createStepL g (runEffectL g x.1) x.1 a).1
            (createStepL g (runEffectL g x.1) x.1 a).2 := by
        intro a x
        have := (mem_children g).mp x.2
        have ihc := ih (g.nEff - x.1) (by omega) x.1 (fresh x.1 a) rfl
        unfold createStepL createStep
        split
        · split
          · exact ⟨rfl, RPath.ofPath g (Path.frame g ⟨rfl, rfl, rfl, rfl⟩)⟩
          · exact ⟨ihc.1, RPath.pre g ihc.2 (fresh_same x.1 a)⟩
        · exact ⟨rfl, RPath.refl g a⟩
      refine ⟨?_, ?_⟩
      · rw [foldLA_fst _ (fun a (x : {c // c ∈ children g e}) =>
          if a.exc = false ∧ a.dead e = false then createStep g (runEffect g x.1) x.1 a else a)]
        · apply foldl_congr_map (φ := fun x => x.1)
          · simp
          · intro a x; rfl
        · intro a x _
          split
          · exact (hc a x).1
          · rfl
      · refine (runBodyL_rpath g e st).trans g ?_
        refine foldLA_rpath g _ _ _ (_, []) (RPath.refl g _) (fun a x _ => ?_)
        split
        · exact (hc a x).2
        · exact RPath.refl g a

/-- Visiting an effect during a flush (step 2.e of sec-traverseeffecttree, step 1.d of
  sec-runusereffects) with the log of the reads. -/
def visitL (st : St V) (e : Nat) : St V × List (Sig × V) :=
  if st.exc = true then (st, []) else
  if st.live e = true then
    if (isDirtyEff g st e).1 = true then runEffectL g e (isDirtyEff g st e).2
    else ((isDirtyEff g st e).2, [])
  else (st, [])

theorem visitL_both (st : St V) (e : Nat) :
    (visitL g st e).1 = visit g st e ∧ RPath g st (visitL g st e).1 (visitL g st e).2 := by
  unfold visitL visit
  split
  · exact ⟨rfl, RPath.refl g st⟩
  · split
    · dsimp only
      split
      · have h := runEffectL_both g _ e (isDirtyEff g st e).2 rfl
        exact ⟨h.1, RPath.pre g h.2 (isDirtyEff_same g st e)⟩
      · exact ⟨rfl, RPath.ofPath g (Path.frame g (isDirtyEff_same g st e))⟩
    · exact ⟨rfl, RPath.refl g st⟩

theorem visitsL_both (l : List Nat) (st : St V) :
    (foldLA (visitL g) l (st, [])).1 = l.foldl (visit g) st ∧
    RPath g st (foldLA (visitL g) l (st, [])).1 (foldLA (visitL g) l (st, [])).2 :=
  ⟨foldLA_fst _ _ l _ (fun a x _ => (visitL_both g a x).1),
   foldLA_rpath g _ st l _ (RPath.refl g st) (fun a x _ => (visitL_both g a x).2)⟩

/-- A traversal of a batch (step 5.c of sec-processbatch) with the log of the reads of its
  teardowns. -/
def passL (st : St V) : St V × List (Sig × V) :=
  foldLA (visitL g) (travList g) ({ st with sched := [], again := false }, [])

theorem passL_fst (st : St V) : (passL g st).1 = pass g st :=
  (visitsL_both g _ _).1

theorem passL_rpath (st : St V) : RPath g st (passL g st).1 (passL g st).2 :=
  RPath.pre g (visitsL_both g _ _).2 ⟨rfl, rfl, rfl, rfl⟩

/-- The end of a batch (steps 6 to 12 of sec-processbatch) with the log of the reads of the
  teardowns of its user effects (step 9). -/
def commitL (st : St V) : St V × List (Sig × V) :=
  let r := foldLA (visitL g) (userRun g st) (commitStart st, [])
  ({ r.1 with tview := prune r.1.tview r.1.prev, held := [], mid := false }, r.2)

theorem commitL_fst (st : St V) : (commitL g st).1 = commit g st := by
  unfold commitL commit
  dsimp only
  rw [(visitsL_both g _ _).1]
  rfl

/-- A step of a flush (step 5 of sec-processbatch, then steps 6 to 12 when the batch ends) with the
  log of the reads of its traversal and, when the batch ends, of its user effects. -/
def stepL (st : St V) : St V × List (Sig × V) :=
  let r1 := passL g st
  if r1.1.exc = true then r1 else
  if r1.1.again = true then ({ r1.1 with mid := true }, r1.2) else
  ((commitL g r1.1).1, r1.2 ++ (commitL g r1.1).2)

theorem stepL_fst (st : St V) : (stepL g st).1 = step g st := by
  unfold stepL step
  have hp := passL_fst g st
  generalize passL g st = r at hp ⊢
  obtain ⟨s1, l1⟩ := r
  dsimp only at hp ⊢
  subst hp
  split
  · rfl
  · split
    · rfl
    · exact commitL_fst g _

/-- The loop of a flush (step 3 of sec-flushbatch) with the log of every read of a teardown. -/
def flushLoopL : Nat → St V → Outcome V × List (Sig × V)
  | 0, st => (if st.sched = [] ∧ st.mid = false then .ok st else .depthExceeded st, [])
  | n + 1, st => if st.sched = [] ∧ st.mid = false then (.ok st, []) else
    if (stepL g st).1.exc = true then (.error (stepL g st).1, (stepL g st).2) else
    ((flushLoopL n (stepL g st).1).1, (stepL g st).2 ++ (flushLoopL n (stepL g st).1).2)

theorem flushLoopL_fst : ∀ (n : Nat) (st : St V), (flushLoopL g n st).1 = flushLoop g n st
  | 0, _ => rfl
  | n + 1, st => by
    simp only [flushLoopL, flushLoop, stepL_fst]
    split
    · rfl
    · split
      · rfl
      · exact flushLoopL_fst n _

/-- Flush (sec-flush, sec-flushbatch) with the log of every read of a teardown. -/
def flushL (n : Nat) (st : St V) : Outcome V × List (Sig × V) :=
  (flush g n st,
    (flushLoopL g n { st with flushing := true, tview := st.prev, mid := false, exc := false }).2)

theorem flushL_fst (n : Nat) (st : St V) : (flushL g n st).1 = flush g n st := rfl

/-! ### Operations outside a flush -/

/-- DestroyEffect (sec-destroyeffect) called from outside a flush (`destroyTop`) with the log of
  the reads of the teardowns it calls. -/
def destroyTopL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.dead e = true then (st, []) else destroyL g e st

theorem destroyTopL_both (e : Nat) (st : St V) :
    (destroyTopL g e st).1 = destroyTop g e st ∧
    RPath g st (destroyTopL g e st).1 (destroyTopL g e st).2 := by
  unfold destroyTopL destroyTop
  split
  · exact ⟨rfl, RPath.refl g st⟩
  · exact ⟨destroyL_fst g _ e st rfl, destroyL_rpath g _ e st rfl⟩

/-- SuspendOwnedEffects (sec-suspendownedeffects) with the log of the reads of the teardown of the
  effect (step 1.b) and of those of its destroyed children (step 1.f). -/
def suspendL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.dead e = true then (st, []) else
  match st.td e with
  | none => (st, [])
  | some p =>
    let r1 := runTdL g p { st with td := fset st.td e none, ev := st.ev ++ [.suspend e] }
    let st1 := r1.1
    let deps' := if g.variant = .keepDeps then st1.effDeps else fset st1.effDeps e []
    let st2 : St V := { st1 with
      ds := linkEff g e (sigs (st1.effDeps e)) [] st1.ds
      effDeps := deps'
      susp := fset st1.susp e true
      kidsGen := fset st1.kidsGen e (st1.kidsGen e + 1) }
    ((destroyKidsL g (fun c => decide (g.kind c ≠ .root)) e st2).1,
      r1.2 ++ (destroyKidsL g (fun c => decide (g.kind c ≠ .root)) e st2).2)

theorem suspendL_both (e : Nat) (st : St V) :
    (suspendL g e st).1 = suspend g e st ∧ RPath g st (suspendL g e st).1 (suspendL g e st).2 := by
  unfold suspendL suspend
  split
  · exact ⟨rfl, RPath.refl g st⟩
  · cases st.td e with
    | none => exact ⟨rfl, RPath.refl g st⟩
    | some p =>
      dsimp only
      refine ⟨by rw [destroyKidsL_fst, runTdL_fst], ?_⟩
      exact RPath.pre g ((runTdL_rpath g p _).trans g (RPath.pre g (destroyKidsL_rpath g _ e _)
        ⟨rfl, rfl, rfl, rfl⟩)) ⟨rfl, rfl, rfl, rfl⟩

/-- ResumeOwnedEffects (sec-resumeownedeffects) with the log of the reads. -/
def resumeOwnedL (e : Nat) (st : St V) : St V × List (Sig × V) :=
  if st.susp e = true ∧ st.dead e = false ∧ e < g.nEff then
    let r := runEffectL g e st
    ({ r.1 with susp := fset r.1.susp e false, held := st.held.filter (· ≠ e), exc := false }, r.2)
  else (st, [])

theorem resumeOwnedL_both (e : Nat) (st : St V) :
    (resumeOwnedL g e st).1 = resumeOwned g e st ∧
    RPath g st (resumeOwnedL g e st).1 (resumeOwnedL g e st).2 := by
  unfold resumeOwnedL resumeOwned
  split
  · dsimp only
    have h := runEffectL_both g _ e st rfl
    refine ⟨by rw [h.1], RPath.post g h.2 ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, RPath.refl g st⟩

/-! ### The values that the logged reads returned -/

/-- **Every read of a teardown from a state of the traversals of a batch** (sec-teardownvalue,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes). If `st`
  satisfies `TInv a W` (a batch that started with the source values `a`) and an operation goes from
  `st` with the reads `l`, then every read in `l` returned, at the state `st''` where it happened
  (reached from `st` by elementary steps, with `W''` the sources that a teardown wrote since the
  last write of user code to them in the batch), the meaning of the signal for the source values
  "current value if in `W''`, `a` otherwise". -/
theorem tinv_reads {a : Nat → V} {W : Nat → Bool} {st st' : St V} {l : List (Sig × V)}
    (h : TInv a W st) (hr : RPath g st st' l) :
    ∀ x ∈ l, ∃ st'' W'', VSteps g (st, W) (st'', W'') ∧
      x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else a i, st''.src.ver⟩ x.1 := by
  obtain ⟨_, _, hl⟩ := hr W
  intro x hx
  obtain ⟨st'', W'', hs, hv⟩ := hl x hx
  exact ⟨st'', W'', hs, hv.trans (traversal_view_val g h hs x.1)⟩

/-- The same for a source: the value read is the value of the source when the batch started, or
  the value that the source has at the time of the read when a teardown wrote it since the last
  write of user code to it in the batch. -/
theorem tinv_reads_src {a : Nat → V} {W : Nat → Bool} {st st' : St V} {l : List (Sig × V)}
    (h : TInv a W st) (hr : RPath g st st' l) (i : Nat) (v : V) (hx : (Sig.src i, v) ∈ l) :
    v = a i ∨ ∃ st'' W'', VSteps g (st, W) (st'', W'') ∧ W'' i = true ∧ v = st''.src.val i := by
  obtain ⟨st'', W'', hs, hv⟩ := tinv_reads g h hr _ hx
  simp only [trueVal] at hv
  by_cases hw : W'' i = true
  · simp only [hw, ↓reduceIte] at hv; exact Or.inr ⟨st'', W'', hs, hw, hv⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hv; exact Or.inl hv

/-- **Every read of a teardown of a traversal of a batch** (step 5.c of sec-processbatch): the
  logged traversal is the traversal, and each of its reads is as `tinv_reads` says. -/
theorem pass_reads {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st) :
    (passL g st).1 = pass g st ∧
    ∀ x ∈ (passL g st).2, ∃ st'' W'', VSteps g (st, W) (st'', W'') ∧
      x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else a i, st''.src.ver⟩ x.1 :=
  ⟨passL_fst g st, tinv_reads g h (passL_rpath g st)⟩

/-- **Every read of a teardown while the user effects of a batch run** (steps 6 to 12 of
  sec-processbatch, step 3 of sec-recordpreviousvalue). Let the traversals of a batch that started
  with the values `a` end in `st` (`TInv a W st`). The logged commit is the commit, and each of its
  reads returned, at the state where it happened, the meaning of the signal for the source values
  of `commit_view`: current value if a teardown wrote the source since the user effects started
  (`W''`); `a` if the batch wrote it, no teardown wrote it in the batch, and no user effect has
  written it since; its value when the user effects started otherwise. -/
theorem commit_reads {a : Nat → V} {W : Nat → Bool} {st : St V} (h : TInv a W st) :
    (commitL g st).1 = commit g st ∧
    ∀ x ∈ (commitL g st).2, ∃ st'' W'', VSteps g (commitStart st, fun _ => false) (st'', W'') ∧
      x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else
        if st''.prev i = none ∧ W i = false ∧ (st.prev i).isSome = true then a i else st.src.val i,
        st''.src.ver⟩ x.1 := by
  refine ⟨commitL_fst g st, fun x hx => ?_⟩
  obtain ⟨_, _, hl⟩ := (visitsL_both g (userRun g st) (commitStart st)).2 (fun _ => false)
  obtain ⟨st'', W'', hs, hv⟩ := hl x hx
  refine ⟨st'', W'', hs, hv.trans ?_⟩
  unfold viewVal
  congr 2
  funext i
  exact commit_view g h hs i

/-- **Every read of a teardown called outside a flush** (reactivity.inv.teardown-view: "A teardown
  run outside a flush sees the current values", reactivity.effect.teardown-current-values-outside-flush).
  From a reachable state, every read logged by an operation that runs between flushes returned the
  meaning of the signal for the values that the sources had at the time of the read. The content is
  that no such operation is in a flush (`RAnch.inv`, `OInv.step`); the view function itself is
  the current values when no flush runs, by its definition (step 1 of sec-teardownvalue). -/
theorem outside_reads {st st' : St V} {l : List (Sig × V)} (h : Reachable g st)
    (hr : RPath g st st' l) :
    ∀ x ∈ l, ∃ st'' W'', VSteps g (st, fun _ => false) (st'', W'') ∧ x.2 = trueVal g st''.src x.1 := by
  obtain ⟨a, ha⟩ := reachable_anchor g h
  obtain ⟨_, _, hl⟩ := hr (fun _ => false)
  intro x hx
  obtain ⟨st'', W'', hs, hv⟩ := hl x hx
  have : ∀ p q, VSteps g p q → OInv a p.1 → OInv a q.1 := by
    intro p q hs
    induction hs with
    | refl => exact id
    | tail _ s ih => exact fun h => OInv.step g s (ih h)
  have ho : st''.flushing = false := (this _ _ hs ha.inv).1
  have hw : viewSrc st'' = st''.src.val := funext (fun i => by simp [viewSrc, ho])
  refine ⟨st'', W'', hs, hv.trans ?_⟩
  simp only [viewVal, hw]

end

end SvelteReactivity.TView
