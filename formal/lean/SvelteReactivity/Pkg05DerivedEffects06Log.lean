/-
  Annex D.1, package 05-derived-effects-06: the history of the writes, and of the reads of
  teardowns, of a flush (effect.teardown.values, effect.teardown.write).

  As `Rows0507Reads.lean` does for the reads only, this file defines a logging copy of each
  operation of the base machine that can call a teardown or run an effect function. The log (`HE`)
  has, in the order in which they happen, the reads of the teardowns with the values that Get
  returned, the writes of the teardowns and the changing writes of the effect functions. Two facts
  connect a copy (`*H`) with the operation: its state is that of the operation (`*H_fst`), and its
  log is a history of the elementary steps from the start of the operation to its end (`HRun`).

  Clause references: sec-runteardown, sec-teardownvalue, sec-teardown-view, sec-teardownwrite,
  sec-recordpreviousvalue, sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect,
  sec-createeffect, sec-handleerror, sec-invokeerrorboundary, sec-traverseeffecttree,
  sec-runusereffects.
-/
import SvelteReactivity.Rows0507Flush
import SvelteReactivity.Pkg05DerivedEffects06Depth

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity
open SvelteReactivity.TView (VSame tdw fresh_same isDirtyEff_same selfInvalIf_same recheck_same)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- An entry of the history: a read of a teardown with the value that Get returned
  (sec-teardownvalue), a write of a teardown with the value that the source has after it (the
  written value, or the current one if the equality function of the source finds them equal), or a
  write of an effect function that changed the source. -/
inductive HE (V : Type) where
  | rd (s : Sig) (v : V)
  | tw (i : Nat) (v : V)
  | uw (i : Nat) (v : V)
  deriving DecidableEq, Repr

section
variable (g : Graph V)

/-- `l` is the history of a sequence of elementary steps from the first state to the second: reads
  of the teardown view (`viewVal`), Sets of teardowns with TeardownWrite (`tdw`), Sets of effect
  functions, and changes of anything else. -/
inductive HRun : St V → List (HE V) → St V → Prop
  | nil (st : St V) : HRun st [] st
  | frame {a b c : St V} {l : List (HE V)} : VSame a b → HRun b l c → HRun a l c
  | rd {a c : St V} {l : List (HE V)} (s : Sig) : HRun a l c → HRun a (.rd s (viewVal g a s) :: l) c
  | tw {a c : St V} {l : List (HE V)} (i : Nat) (v : V) : HRun (tdw g a i v) l c →
      HRun a (.tw i ((tdw g a i v).src.val i) :: l) c
  | uw {a c : St V} {l : List (HE V)} (i : Nat) (v : V) : ¬ g.srcEquals i v (a.src.val i) = true →
      HRun (set g a i v) l c → HRun a (.uw i v :: l) c

/-- The same with the arguments in the order of the copies. -/
def HPath (st st' : St V) (l : List (HE V)) : Prop := HRun g st l st'

theorem HRun.append {a b c : St V} {l1 l2 : List (HE V)} (h1 : HRun g a l1 b) (h2 : HRun g b l2 c) :
    HRun g a (l1 ++ l2) c := by
  induction h1 with
  | nil => exact h2
  | frame h _ ih => exact .frame h (ih h2)
  | rd s _ ih => exact .rd s (ih h2)
  | tw i v _ ih => exact .tw i v (ih h2)
  | uw i v hv _ ih => exact .uw i v hv (ih h2)

theorem HRun.refl (st : St V) : HPath g st st [] := .nil st

theorem HRun.ofSame {a b : St V} (h : VSame a b) : HPath g a b [] := .frame h (.nil b)

theorem HPath.trans {a b c : St V} {l1 l2 : List (HE V)} (h1 : HPath g a b l1) (h2 : HPath g b c l2) :
    HPath g a c (l1 ++ l2) := HRun.append g h1 h2

theorem HRun.trans' {a b c : St V} {l1 l2 : List (HE V)} (h1 : HPath g a b l1) (h2 : HPath g b c l2) :
    HPath g a c (l1 ++ l2) := HRun.append g h1 h2

theorem HRun.pre {a b c : St V} {l : List (HE V)} (p : HPath g b c l) (h : VSame a b) : HPath g a c l :=
  .frame h p

theorem HRun.post {a b c : St V} {l : List (HE V)} (p : HPath g a b l) (h : VSame b c) : HPath g a c l := by
  have := HRun.append g p (HRun.ofSame g h)
  rwa [List.append_nil] at this

/-! ### Logs and folds -/

/-- A fold of an operation that logs reads (the folds over the children in sec-destroyeffectchildren,
  sec-runeffect, and over the effects in sec-traverseeffecttree and sec-runusereffects): the state
  is threaded as in `List.foldl`, the logs are concatenated in order. -/
def foldLH {α : Type} (f : St V → α → St V × List (HE V)) (l : List α)
    (acc : St V × List (HE V)) : St V × List (HE V) :=
  l.foldl (fun acc x => ((f acc.1 x).1, acc.2 ++ (f acc.1 x).2)) acc

theorem foldLH_fst {α : Type} (f : St V → α → St V × List (HE V)) (f0 : St V → α → St V) :
    ∀ (l : List α) (acc : St V × List (HE V)), (∀ a x, x ∈ l → (f a x).1 = f0 a x) →
      (foldLH f l acc).1 = l.foldl f0 acc.1
  | [], _, _ => rfl
  | x :: l, acc, hf => by
    simp only [foldLH, List.foldl_cons] at *
    rw [← hf acc.1 x (by simp)]
    exact foldLH_fst f f0 l _ (fun a y hy => hf a y (by simp [hy]))


theorem foldLH_hrun {α : Type} (f : St V → α → St V × List (HE V)) (st : St V) :
    ∀ (l : List α) (acc : St V × List (HE V)), HPath g st acc.1 acc.2 →
      (∀ a x, x ∈ l → HPath g a (f a x).1 (f a x).2) →
      HPath g st (foldLH f l acc).1 (foldLH f l acc).2
  | [], _, h, _ => h
  | x :: l, acc, h, hf => by
    simp only [foldLH, List.foldl_cons] at *
    exact foldLH_hrun f st l _ (h.trans g (hf acc.1 x (by simp)))
      (fun a y hy => hf a y (by simp [hy]))

/-! ### Teardowns and effect functions -/

/-- `runTd` (step 4 of sec-runteardown) with its history. -/
def runTdH : Eff V → St V → St V × List (HE V)
  | .done, st => (st, [])
  | .read s k, st => ((runTdH (k (viewVal g st s)) st).1,
      .rd s (viewVal g st s) :: (runTdH (k (viewVal g st s)) st).2)
  | .readU s k, st => ((runTdH (k (viewVal g st s)) st).1,
      .rd s (viewVal g st s) :: (runTdH (k (viewVal g st s)) st).2)
  | .write i v next, st => ((runTdH next (tdw g st i v)).1,
      .tw i ((tdw g st i v).src.val i) :: (runTdH next (tdw g st i v)).2)
  | .throw, st => (st, [])

theorem runTdH_fst : ∀ (p : Eff V) (st : St V), (runTdH g p st).1 = runTd g p st
  | .done, _ => rfl
  | .throw, _ => rfl
  | .read _ k, st => by simp only [runTdH, runTd]; exact runTdH_fst _ st
  | .readU _ k, st => by simp only [runTdH, runTd]; exact runTdH_fst _ st
  | .write i v next, st => by simp only [runTdH, runTd]; exact runTdH_fst next _

theorem runTdH_hrun : ∀ (p : Eff V) (st : St V), HPath g st (runTdH g p st).1 (runTdH g p st).2
  | .done, st => HRun.refl g st
  | .throw, st => HRun.refl g st
  | .read s k, st => by simp only [runTdH]; exact .rd s (runTdH_hrun (k (viewVal g st s)) st)
  | .readU s k, st => by simp only [runTdH]; exact .rd s (runTdH_hrun (k (viewVal g st s)) st)
  | .write i v next, st => by simp only [runTdH]; exact .tw i v (runTdH_hrun next (tdw g st i v))

/-- RunTeardown (sec-runteardown) with its history. -/
def runTeardownH (d : Bool) (e : Nat) (st : St V) : St V × List (HE V) :=
  match st.td e with
  | none => (st, [])
  | some p => runTdH g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }

theorem runTeardownH_fst (d : Bool) (e : Nat) (st : St V) :
    (runTeardownH g d e st).1 = runTeardown g d e st := by
  unfold runTeardownH runTeardown
  cases st.td e with
  | none => rfl
  | some p => exact runTdH_fst g _ _

theorem runTeardownH_hrun (d : Bool) (e : Nat) (st : St V) :
    HPath g st (runTeardownH g d e st).1 (runTeardownH g d e st).2 := by
  unfold runTeardownH
  cases st.td e with
  | none => exact HRun.refl g st
  | some p => exact HRun.pre g (runTdH_hrun g _ _) ⟨rfl, rfl, rfl, rfl⟩

/-- The changing writes of the function of `e` (step 6 of sec-updatereaction), in order: the
  recursion follows `execEff`. -/
def execEffW (e : Nat) : Eff V → List (Dep V) → List Nat → St V → List (HE V)
  | .done, _, _, _ => []
  | .read s k, acc, ws, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    execEffW e (k r.2) (record acc s (curVer st.src r.1 s) r.2) ws { st with ds := r.1 }
  | .write i v next, acc, ws, st =>
    let st' := setBy g e st i v
    let ws' := if ¬ g.srcEquals i v (st.src.val i) = true ∧ st'.effStatus e = .clean then ws ++ [i] else ws
    if g.srcEquals i v (st.src.val i) = true then execEffW e next acc ws' st'
    else .uw i v :: execEffW e next acc ws' st'
  | .readU s k, acc, ws, st =>
    let r := getU g st.src [sigs acc] s st.ds
    execEffW e (k r.2) acc ws { st with ds := r.1 }
  | .throw, _, _, _ => []

theorem execEffW_hrun (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    HPath g st (execEff g e p acc ws st).1 (execEffW g e p acc ws st)
  | .done, _, _, st => HRun.refl g st
  | .throw, _, _, st => HRun.ofSame g ⟨rfl, rfl, rfl, rfl⟩
  | .read s k, acc, ws, st => by
    simp only [execEff, execEffW]
    exact HRun.pre g (execEffW_hrun e _ _ _ _) ⟨rfl, rfl, rfl, rfl⟩
  | .readU s k, acc, ws, st => by
    simp only [execEff, execEffW]
    exact HRun.pre g (execEffW_hrun e _ _ _ _) ⟨rfl, rfl, rfl, rfl⟩
  | .write i v next, acc, ws, st => by
    simp only [execEff, execEffW]
    by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [ite_eq_left hv, setBy_self g e st i v hv]
      exact execEffW_hrun e next _ _ _
    · rw [ite_eq_right hv]
      exact .uw i v hv (HRun.pre g (execEffW_hrun e next _ _ _) ⟨rfl, rfl, rfl, rfl⟩)

/-- The changing writes of the run of `e` (`runEff`). -/
def runEffW (e : Nat) (st : St V) : List (HE V) := execEffW g e (g.eff e) [] [] (runStart e st)

theorem runEffW_hrun (e : Nat) (st : St V) : HPath g st (runEff g e st) (runEffW g e st) := by
  unfold runEff runEffW
  dsimp only
  have h0 := HRun.pre g (execEffW_hrun g e (g.eff e) [] [] (runStart e st)) (a := st) ⟨rfl, rfl, rfl, rfl⟩
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0 ⊢
  obtain ⟨st3, acc, ws⟩ := r
  dsimp only at h0 ⊢
  split
  · exact HRun.post g h0 ⟨rfl, rfl, rfl, rfl⟩
  · refine HRun.post g h0 ?_
    have h3 : VSame st3 (commitEff g e acc st3) := ⟨rfl, rfl, rfl, rfl⟩
    have h2 := selfInvalIf_same e acc ws (commitEff g e acc st3)
    have h1 := recheck_same e (selfInvalIf e acc ws (commitEff g e acc st3))
    exact ((h3.trans h2).trans h1).trans ⟨rfl, rfl, rfl, rfl⟩

/-! ### Destroying effects -/

/-- `destroyTail` (steps 3 to 6 of sec-destroyeffect) with the log of the reads of the teardown. -/
def destroyTailH (e : Nat) (st : St V) : St V × List (HE V) :=
  let r := runTeardownH g true e
    { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true }
  ({ r.1 with ev := r.1.ev ++ [.destroy e], kidsGen := fset r.1.kidsGen e (r.1.kidsGen e + 1) }, r.2)

theorem destroyTailH_fst (e : Nat) (st : St V) : (destroyTailH g e st).1 = destroyTail g e st := by
  unfold destroyTailH destroyTail
  dsimp only
  rw [runTeardownH_fst]

theorem destroyTailH_hrun (e : Nat) (st : St V) :
    HPath g st (destroyTailH g e st).1 (destroyTailH g e st).2 := by
  unfold destroyTailH
  dsimp only
  exact HRun.post g (HRun.pre g (runTeardownH_hrun g true e _) ⟨rfl, rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl, rfl⟩

/-- DestroyEffect (sec-destroyeffect) with the log of the reads of the teardowns it calls,
  its descendants' first (step 2, sec-destroyeffectchildren). -/
def destroyH (e : Nat) (st : St V) : St V × List (HE V) :=
  let r := foldLH (fun a (x : {c // c ∈ children g e}) =>
    if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyH x.1 a else (a, []))
    (children g e).attach (st, [])
  ((destroyTailH g e r.1).1, r.2 ++ (destroyTailH g e r.1).2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem destroyH_eq (e : Nat) (st : St V) : destroyH g e st =
    (let r := foldLH (fun a (x : {c // c ∈ children g e}) =>
      if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyH g x.1 a else (a, []))
      (children g e).attach (st, [])
    ((destroyTailH g e r.1).1, r.2 ++ (destroyTailH g e r.1).2)) := by
  rw [destroyH]

theorem destroyH_fst : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (destroyH g e st).1 = destroy g e st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyH_eq, destroy_eq]
  dsimp only
  rw [destroyTailH_fst]
  congr 1
  rw [foldLH_fst _ (fun a (x : {c // c ∈ children g e}) =>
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

theorem destroyH_hrun : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    HPath g st (destroyH g e st).1 (destroyH g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyH_eq]
  dsimp only
  refine HRun.trans' g ?_ (destroyTailH_hrun g e _)
  refine foldLH_hrun g _ st _ (st, []) (HRun.refl g st) (fun a x _ => ?_)
  have := (mem_children g).mp x.2
  split
  · exact ih (g.nEff - x.1) (by omega) x.1 a rfl
  · exact HRun.refl g a

/-- `destroyKids` (sec-destroyeffectchildren, step 3 of sec-runeffect) with the log of the reads. -/
def destroyKidsH (P : Nat → Bool) (e : Nat) (st : St V) : St V × List (HE V) :=
  foldLH (fun a c => if a.dead c = false ∧ P c = true then destroyH g c a else (a, []))
    (children g e) (st, [])

theorem destroyKidsH_fst (P : Nat → Bool) (e : Nat) (st : St V) :
    (destroyKidsH g P e st).1 = destroyKids g P e st := by
  unfold destroyKidsH destroyKids
  apply foldLH_fst
  intro a c _
  split
  · exact destroyH_fst g _ c a rfl
  · rfl

theorem destroyKidsH_hrun (P : Nat → Bool) (e : Nat) (st : St V) :
    HPath g st (destroyKidsH g P e st).1 (destroyKidsH g P e st).2 := by
  unfold destroyKidsH
  refine foldLH_hrun g _ st _ (st, []) (HRun.refl g st) (fun a c _ => ?_)
  split
  · exact destroyH_hrun g _ c a rfl
  · exact HRun.refl g a

/-! ### Creating and running effects -/

/-- `createStep` (sec-createeffect) with the log of the reads of the run of the child. -/
def createStepH (run : St V → St V × List (HE V)) (c : Nat) (st : St V) :
    St V × List (HE V) :=
  if st.dead c = true then
    if g.kind c = .user then ({ fresh c st with sched := (fresh c st).sched ++ [c] }, [])
    else run (fresh c st)
  else (st, [])

/-- `runBody` (steps 3 to 8 of sec-runeffect) with the log of the reads of the teardowns it calls:
  those of the destroyed children (step 3) and that of the effect (step 4). The function of the
  effect (`runEff`) calls no teardown. -/
def runBodyH (e : Nat) (st : St V) : St V × List (HE V) :=
  let r1 := destroyKidsH g (destroyable g e) e st
  let r2 := runTeardownH g false e r1.1
  let st3 := runEff g e r2.1
  let tdn := if st3.exc = true then none else g.teardown e (st3.effDeps e)
  ({ st3 with td := fset st3.td e tdn, ev := st3.ev ++ [.run e tdn.isSome],
              kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) },
    r1.2 ++ r2.2 ++ runEffW g e r2.1)

theorem runBodyH_fst (e : Nat) (st : St V) : (runBodyH g e st).1 = runBody g e st := by
  unfold runBodyH runBody
  dsimp only
  rw [destroyKidsH_fst, runTeardownH_fst]

theorem runBodyH_hrun (e : Nat) (st : St V) :
    HPath g st (runBodyH g e st).1 (runBodyH g e st).2 := by
  unfold runBodyH
  dsimp only
  have h := ((destroyKidsH_hrun g (destroyable g e) e st).trans g
    (runTeardownH_hrun g false e _)).trans g (runEffW_hrun g e _)
  exact HRun.post g h ⟨rfl, rfl, rfl, rfl⟩

/-- The boundary search (step 2 of sec-invokeerrorboundary) with the log of the reads of the
  teardowns of the content that the boundary destroys. -/
def boundaryUpH (a : Nat) (st : St V) : St V × List (HE V) :=
  if g.boundary a = true ∧ st.dead a = false then
    if st.effRan a = true then
      destroyKidsH g (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
    else (st, [])
  else match g.parent a with
    | none => (st, [])
    | some p =>
      if _hp : p < a then
        if g.kind a = .root ∧ st.born a p ≠ st.kidsGen p then (st, []) else boundaryUpH p st
      else (st, [])
termination_by a

theorem boundaryUpH_both : ∀ (a : Nat) (st : St V),
    (boundaryUpH g a st).1 = boundaryUp g a st ∧
    HPath g st (boundaryUpH g a st).1 (boundaryUpH g a st).2 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUpH, boundaryUp]
  split
  · split
    · exact ⟨destroyKidsH_fst g _ a _,
        HRun.pre g (destroyKidsH_hrun g _ a _) ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, HRun.refl g st⟩
  · cases g.parent a with
    | none => exact ⟨rfl, HRun.refl g st⟩
    | some p =>
      dsimp only
      split
      · rename_i hp
        split
        · exact ⟨rfl, HRun.refl g st⟩
        · exact ih p hp st
      · exact ⟨rfl, HRun.refl g st⟩

/-- InvokeErrorBoundary (sec-invokeerrorboundary) with the log of the reads. -/
def invokeBoundaryH (a : Nat) (st : St V) : St V × List (HE V) :=
  if st.dead a = true then ({ st with exc := false }, []) else boundaryUpH g a st

theorem invokeBoundaryH_both (a : Nat) (st : St V) :
    (invokeBoundaryH g a st).1 = invokeBoundary g a st ∧
    HPath g st (invokeBoundaryH g a st).1 (invokeBoundaryH g a st).2 := by
  unfold invokeBoundaryH invokeBoundary
  split
  · exact ⟨rfl, HRun.ofSame g (⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact boundaryUpH_both g a st

/-- HandleError (sec-handleerror) with the log of the reads. -/
def handleErrorH (e : Nat) (st : St V) : St V × List (HE V) :=
  if st.effRan e = false ∧ g.kind e ≠ .user then
    let r1 := destroyH g e { st with exc := false }
    match g.parent e with
    | none => ({ r1.1 with exc := true }, r1.2)
    | some p =>
      ((invokeBoundaryH g p { r1.1 with exc := true }).1,
        r1.2 ++ (invokeBoundaryH g p { r1.1 with exc := true }).2)
  else invokeBoundaryH g e st

theorem handleErrorH_both (e : Nat) (st : St V) :
    (handleErrorH g e st).1 = handleError g e st ∧
    HPath g st (handleErrorH g e st).1 (handleErrorH g e st).2 := by
  unfold handleErrorH handleError
  split
  · dsimp only
    have h1 := HRun.pre g (destroyH_hrun g _ e { st with exc := false } rfl)
      (a := st) ⟨rfl, rfl, rfl, rfl⟩
    have f1 := destroyH_fst g _ e { st with exc := false } rfl
    generalize destroyH g e { st with exc := false } = r at h1 f1 ⊢
    obtain ⟨s1, l1⟩ := r
    dsimp only at h1 f1 ⊢
    rw [← f1]
    cases g.parent e with
    | none =>
      refine ⟨rfl, ?_⟩
      simpa using h1.trans g (HRun.ofSame g (a := s1) (b := { s1 with exc := true })
        ⟨rfl, rfl, rfl, rfl⟩)
    | some p =>
      dsimp only
      refine ⟨(invokeBoundaryH_both g p _).1, ?_⟩
      have := h1.trans g ((HRun.ofSame g (a := s1) (b := { s1 with exc := true })
        ⟨rfl, rfl, rfl, rfl⟩).trans g (invokeBoundaryH_both g p _).2)
      simpa using this
  · exact invokeBoundaryH_both g e st

/-- RunEffect (sec-runeffect) of `e`, with the children that its run creates (sec-createeffect),
  and the log of the reads of every teardown called meanwhile. -/
def runEffectH (e : Nat) (st : St V) : St V × List (HE V) :=
  if st.dead e = true then (st, []) else
  let r1 := runBodyH g e st
  if r1.1.exc = true then ((handleErrorH g e r1.1).1, r1.2 ++ (handleErrorH g e r1.1).2) else
  let r2 := foldLH (fun a (x : {c // c ∈ children g e}) =>
    if a.exc = false ∧ a.dead e = false then createStepH g (runEffectH x.1) x.1 a else (a, []))
    (children g e).attach (r1.1, [])
  (r2.1, r1.2 ++ r2.2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem runEffectH_eq (e : Nat) (st : St V) : runEffectH g e st =
    (if st.dead e = true then (st, []) else
    let r1 := runBodyH g e st
    if r1.1.exc = true then ((handleErrorH g e r1.1).1, r1.2 ++ (handleErrorH g e r1.1).2) else
    let r2 := foldLH (fun a (x : {c // c ∈ children g e}) =>
      if a.exc = false ∧ a.dead e = false then createStepH g (runEffectH g x.1) x.1 a else (a, []))
      (children g e).attach (r1.1, [])
    (r2.1, r1.2 ++ r2.2)) := by
  rw [runEffectH]

theorem runEffectH_both : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (runEffectH g e st).1 = runEffect g e st ∧
    HPath g st (runEffectH g e st).1 (runEffectH g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [runEffectH_eq, runEffect_eq]
  by_cases hd : st.dead e = true
  · simp only [hd, ↓reduceIte, true_and]; exact HRun.refl g st
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rw [← runBodyH_fst g e st]
    by_cases hx : (runBodyH g e st).1.exc = true
    · simp only [hx, ↓reduceIte]
      exact ⟨(handleErrorH_both g e _).1,
        (runBodyH_hrun g e st).trans g (handleErrorH_both g e _).2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      -- each child: the logged creation is the creation, and it is a logged path
      have hc : ∀ (a : St V) (x : {c // c ∈ children g e}),
          (createStepH g (runEffectH g x.1) x.1 a).1 = createStep g (runEffect g x.1) x.1 a ∧
          HPath g a (createStepH g (runEffectH g x.1) x.1 a).1
            (createStepH g (runEffectH g x.1) x.1 a).2 := by
        intro a x
        have := (mem_children g).mp x.2
        have ihc := ih (g.nEff - x.1) (by omega) x.1 (fresh x.1 a) rfl
        unfold createStepH createStep
        split
        · split
          · exact ⟨rfl, HRun.ofSame g (⟨rfl, rfl, rfl, rfl⟩)⟩
          · exact ⟨ihc.1, HRun.pre g ihc.2 (fresh_same x.1 a)⟩
        · exact ⟨rfl, HRun.refl g a⟩
      refine ⟨?_, ?_⟩
      · rw [foldLH_fst _ (fun a (x : {c // c ∈ children g e}) =>
          if a.exc = false ∧ a.dead e = false then createStep g (runEffect g x.1) x.1 a else a)]
        · apply foldl_congr_map (φ := fun x => x.1)
          · simp
          · intro a x; rfl
        · intro a x _
          split
          · exact (hc a x).1
          · rfl
      · refine (runBodyH_hrun g e st).trans g ?_
        refine foldLH_hrun g _ _ _ (_, []) (HRun.refl g _) (fun a x _ => ?_)
        split
        · exact (hc a x).2
        · exact HRun.refl g a

/-- Visiting an effect during a flush (step 2.e of sec-traverseeffecttree, step 1.d of
  sec-runusereffects) with the log of the reads. -/
def visitH (st : St V) (e : Nat) : St V × List (HE V) :=
  if st.exc = true then (st, []) else
  if st.live e = true then
    if (isDirtyEff g st e).1 = true then runEffectH g e (isDirtyEff g st e).2
    else ((isDirtyEff g st e).2, [])
  else (st, [])

theorem visitH_both (st : St V) (e : Nat) :
    (visitH g st e).1 = visit g st e ∧ HPath g st (visitH g st e).1 (visitH g st e).2 := by
  unfold visitH visit
  split
  · exact ⟨rfl, HRun.refl g st⟩
  · split
    · dsimp only
      split
      · have h := runEffectH_both g _ e (isDirtyEff g st e).2 rfl
        exact ⟨h.1, HRun.pre g h.2 (isDirtyEff_same g st e)⟩
      · exact ⟨rfl, HRun.ofSame g ((isDirtyEff_same g st e))⟩
    · exact ⟨rfl, HRun.refl g st⟩

theorem visitsH_both (l : List Nat) (st : St V) :
    (foldLH (visitH g) l (st, [])).1 = l.foldl (visit g) st ∧
    HPath g st (foldLH (visitH g) l (st, [])).1 (foldLH (visitH g) l (st, [])).2 :=
  ⟨foldLH_fst _ _ l _ (fun a x _ => (visitH_both g a x).1),
   foldLH_hrun g _ st l _ (HRun.refl g st) (fun a x _ => (visitH_both g a x).2)⟩


end

end SvelteReactivity.Pkg05DerivedEffects06
