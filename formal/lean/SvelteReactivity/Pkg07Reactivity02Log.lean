/-
  Annex D.1, package 07-reactivity-02: the history of an operation with the state at each read of a
  teardown.

  The history of `Pkg05DerivedEffects06Log.lean` has the values that the teardowns read, as the base
  machine defines them (`viewVal`). The logging copies of this file (`*S`) follow the same definitions
  line by line and log, for each read of a teardown, the state in which it is made instead of the
  value. Two facts connect a copy with the operation: its state is that of the operation (`*S_fst`),
  and its log is a history of elementary steps (`SRun`), each of which keeps the invariant `Known` of
  `Pkg07Reactivity02Versions.lean`. `SRun.vals` then gives the value that TeardownValue
  (sec-teardownvalue, `tdValue`) computes at every read, and `SRun.hrun` makes the theorems about the
  histories with values apply.

  Clause references: sec-runteardown, sec-teardownvalue, sec-teardown-view, sec-teardownwrite,
  sec-recordpreviousvalue, sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect,
  sec-createeffect, sec-handleerror, sec-invokeerrorboundary, sec-traverseeffecttree,
  sec-runusereffects, sec-suspendownedeffects, sec-resumeownedeffects.
-/
import SvelteReactivity.Pkg07Reactivity02Value

namespace SvelteReactivity.Pkg07Reactivity02

open SvelteReactivity
open SvelteReactivity.TView (VSame tdw)
open SvelteReactivity.Pkg05DerivedEffects06 (HE HRun)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- An entry of the history: a read of a signal by a teardown, with the state in which it is made; a
  write of a teardown with the value that the source has after it; or a write of an effect function
  that changed the source. -/
inductive HS (V : Type) where
  | rd (st : St V) (s : Sig)
  | tw (i : Nat) (v : V)
  | uw (i : Nat) (v : V)

section
variable (g : Graph V)

/-- A change of anything but the sources, [[Previous]] and the teardown view, which keeps the
  invariant of the versions (for the graphs of the theorems). -/
def FSame (a b : St V) : Prop := VSame a b ∧ (g.Acyclic → g.Std → Known g a → Known g b)

theorem FSame.trans {a b c : St V} (h1 : FSame g a b) (h2 : FSame g b c) : FSame g a c :=
  ⟨h1.1.trans h2.1, fun x y h => h2.2 x y (h1.2 x y h)⟩

/-- The deriveds are the same too. -/
theorem fs {a b : St V} (h1 : b.src = a.src) (h2 : b.prev = a.prev) (h3 : b.tview = a.tview)
    (h4 : b.flushing = a.flushing) (h5 : b.ds = a.ds) : FSame g a b :=
  ⟨⟨h1, h2, h3, h4⟩, fun _ _ h => h.of g h1 (fun i e he => Or.inl (by rw [← h2]; exact he))
    (fun i e he => Or.inr (by rw [← h3]; exact he)) h5⟩

theorem fresh_fs (c : Nat) (st : St V) : FSame g st (fresh c st) := fs g rfl rfl rfl rfl rfl

theorem isDirtyEff_fs (st : St V) (e : Nat) : FSame g st (isDirtyEff g st e).2 :=
  ⟨TView.isDirtyEff_same g st e, fun a b h => isDirtyEff_known g a b h e⟩

/-- Step 4 of CommitDependencies for an effect (sec-commitdependencies), or step 3 of DestroyEffect
  (sec-destroyeffect). -/
theorem link_fs {a b : St V} {e : Nat} {old new : List Sig} (h1 : b.src = a.src) (h2 : b.prev = a.prev)
    (h3 : b.tview = a.tview) (h4 : b.flushing = a.flushing) (h5 : b.ds = linkEff g e old new a.ds) :
    FSame g a b :=
  FSame.trans g (b := { a with ds := linkEff g e old new a.ds })
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ hrm h => linkEff_known g hrm h e old new⟩ (fs g h1 h2 h3 h4 h5)

theorem selfInvalIf_fs (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) :
    FSame g st (selfInvalIf e acc ws st) := by
  unfold selfInvalIf
  split
  · unfold selfInval
    refine foldl_induct (I := fun a => FSame g st a) _ _ (fs g rfl rfl rfl rfl rfl) (fun b i _ hb => hb.trans g ?_)
    unfold siStep
    split
    · exact fs g rfl rfl rfl rfl rfl
    · split <;> exact fs g rfl rfl rfl rfl rfl
  · exact fs g rfl rfl rfl rfl rfl

theorem recheck_fs (e : Nat) (st : St V) : FSame g st (recheck e st) := by
  unfold recheck; split <;> exact fs g rfl rfl rfl rfl rfl

/-- `l` is the history of a sequence of elementary steps from the first state to the second: reads of
  teardowns, Sets of teardowns with TeardownWrite (`tdw`), changing Sets of effect functions, and
  changes of anything else. -/
inductive SRun : St V → List (HS V) → St V → Prop
  | nil (st : St V) : SRun st [] st
  | frame {a b c : St V} {l : List (HS V)} : FSame g a b → SRun b l c → SRun a l c
  | rd {a c : St V} {l : List (HS V)} (s : Sig) : SRun a l c → SRun a (.rd a s :: l) c
  | tw {a c : St V} {l : List (HS V)} (i : Nat) (v : V) : SRun (tdw g a i v) l c →
      SRun a (.tw i ((tdw g a i v).src.val i) :: l) c
  | uw {a c : St V} {l : List (HS V)} (i : Nat) (v : V) : ¬ g.srcEquals i v (a.src.val i) = true →
      SRun (set g a i v) l c → SRun a (.uw i v :: l) c

/-- An entry with the value that TeardownValue (sec-teardownvalue) computes in the state of the
  read. -/
def HS.val : HS V → HE V
  | .rd st s => .rd s (tdValue g st s).1
  | .tw i v => .tw i v
  | .uw i v => .uw i v

/-- The history with the values that TeardownValue computes: what the executable prints. -/
def vals (l : List (HS V)) : List (HE V) := l.map (HS.val g)

theorem vals_append (l1 l2 : List (HS V)) : vals g (l1 ++ l2) = vals g l1 ++ vals g l2 := List.map_append

/-- **Every read of a teardown is answered by TeardownValue as the base machine answers it**
  (sec-teardownvalue): the history with the values that the algorithm computes is a history of the
  elementary steps of the base machine, and the invariant holds at its end. -/
theorem SRun.hrun {st st' : St V} {l : List (HS V)} (h : SRun g st l st') (hgr : g.Acyclic) (hrm : g.Std) :
    Known g st → HRun g st (vals g l) st' ∧ Known g st' := by
  induction h with
  | nil st => exact fun h => ⟨.nil st, h⟩
  | frame hf _ ih => exact fun h => ⟨.frame hf.1 (ih (hf.2 hgr hrm h)).1, (ih (hf.2 hgr hrm h)).2⟩
  | @rd a c l s _ ih =>
    intro h
    refine ⟨?_, (ih h).2⟩
    show HRun g a (.rd s (tdValue g a s).1 :: vals g l) c
    rw [tdValue_eq g hgr hrm h s]
    exact .rd s (ih h).1
  | tw i v _ ih =>
    intro h
    exact ⟨.tw i v (ih (tdw_known g h i v)).1, (ih (tdw_known g h i v)).2⟩
  | uw i v hv _ ih =>
    intro h
    exact ⟨.uw i v hv (ih (set_known g h i v)).1, (ih (set_known g h i v)).2⟩

/-- The same with the arguments in the order of the copies. -/
def SPath (st st' : St V) (l : List (HS V)) : Prop := SRun g st l st'

theorem SRun.append {a b c : St V} {l1 l2 : List (HS V)} (h1 : SRun g a l1 b) (h2 : SRun g b l2 c) :
    SRun g a (l1 ++ l2) c := by
  induction h1 with
  | nil => exact h2
  | frame h _ ih => exact .frame h (ih h2)
  | rd s _ ih => exact .rd s (ih h2)
  | tw i v _ ih => exact .tw i v (ih h2)
  | uw i v hv _ ih => exact .uw i v hv (ih h2)

theorem SRun.refl (st : St V) : SPath g st st [] := .nil st

theorem SRun.ofSame {a b : St V} (h : FSame g a b) : SPath g a b [] := .frame h (.nil b)

theorem SPath.trans {a b c : St V} {l1 l2 : List (HS V)} (h1 : SPath g a b l1) (h2 : SPath g b c l2) :
    SPath g a c (l1 ++ l2) := SRun.append g h1 h2

theorem SRun.trans' {a b c : St V} {l1 l2 : List (HS V)} (h1 : SPath g a b l1) (h2 : SPath g b c l2) :
    SPath g a c (l1 ++ l2) := SRun.append g h1 h2

theorem SRun.pre {a b c : St V} {l : List (HS V)} (p : SPath g b c l) (h : FSame g a b) : SPath g a c l :=
  .frame h p

theorem SRun.post {a b c : St V} {l : List (HS V)} (p : SPath g a b l) (h : FSame g b c) : SPath g a c l := by
  have := SRun.append g p (SRun.ofSame g h)
  rwa [List.append_nil] at this

/-! ### Logs and folds -/

/-- A fold of an operation that logs reads (the folds over the children in sec-destroyeffectchildren,
  sec-runeffect, and over the effects in sec-traverseeffecttree and sec-runusereffects): the state
  is threaded as in `List.foldl`, the logs are concatenated in order. -/
def foldLS {α : Type} (f : St V → α → St V × List (HS V)) (l : List α)
    (acc : St V × List (HS V)) : St V × List (HS V) :=
  l.foldl (fun acc x => ((f acc.1 x).1, acc.2 ++ (f acc.1 x).2)) acc

theorem foldLS_fst {α : Type} (f : St V → α → St V × List (HS V)) (f0 : St V → α → St V) :
    ∀ (l : List α) (acc : St V × List (HS V)), (∀ a x, x ∈ l → (f a x).1 = f0 a x) →
      (foldLS f l acc).1 = l.foldl f0 acc.1
  | [], _, _ => rfl
  | x :: l, acc, hf => by
    simp only [foldLS, List.foldl_cons] at *
    rw [← hf acc.1 x (by simp)]
    exact foldLS_fst f f0 l _ (fun a y hy => hf a y (by simp [hy]))


theorem foldLS_srun {α : Type} (f : St V → α → St V × List (HS V)) (st : St V) :
    ∀ (l : List α) (acc : St V × List (HS V)), SPath g st acc.1 acc.2 →
      (∀ a x, x ∈ l → SPath g a (f a x).1 (f a x).2) →
      SPath g st (foldLS f l acc).1 (foldLS f l acc).2
  | [], _, h, _ => h
  | x :: l, acc, h, hf => by
    simp only [foldLS, List.foldl_cons] at *
    exact foldLS_srun f st l _ (h.trans g (hf acc.1 x (by simp)))
      (fun a y hy => hf a y (by simp [hy]))

/-! ### Teardowns and effect functions -/

/-- `runTd` (step 4 of sec-runteardown) with its history. -/
def runTdS : Eff V → St V → St V × List (HS V)
  | .done, st => (st, [])
  | .read s k, st => ((runTdS (k (viewVal g st s)) st).1,
      .rd st s :: (runTdS (k (viewVal g st s)) st).2)
  | .readU s k, st => ((runTdS (k (viewVal g st s)) st).1,
      .rd st s :: (runTdS (k (viewVal g st s)) st).2)
  | .write i v next, st => ((runTdS next (tdw g st i v)).1,
      .tw i ((tdw g st i v).src.val i) :: (runTdS next (tdw g st i v)).2)
  | .throw, st => (st, [])

theorem runTdS_fst : ∀ (p : Eff V) (st : St V), (runTdS g p st).1 = runTd g p st
  | .done, _ => rfl
  | .throw, _ => rfl
  | .read _ k, st => by simp only [runTdS, runTd]; exact runTdS_fst _ st
  | .readU _ k, st => by simp only [runTdS, runTd]; exact runTdS_fst _ st
  | .write i v next, st => by simp only [runTdS, runTd]; exact runTdS_fst next _

theorem runTdS_srun : ∀ (p : Eff V) (st : St V), SPath g st (runTdS g p st).1 (runTdS g p st).2
  | .done, st => SRun.refl g st
  | .throw, st => SRun.refl g st
  | .read s k, st => by simp only [runTdS]; exact .rd s (runTdS_srun (k (viewVal g st s)) st)
  | .readU s k, st => by simp only [runTdS]; exact .rd s (runTdS_srun (k (viewVal g st s)) st)
  | .write i v next, st => by simp only [runTdS]; exact .tw i v (runTdS_srun next (tdw g st i v))

/-- RunTeardown (sec-runteardown) with its history. -/
def runTeardownS (d : Bool) (e : Nat) (st : St V) : St V × List (HS V) :=
  match st.td e with
  | none => (st, [])
  | some p => runTdS g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }

theorem runTeardownS_fst (d : Bool) (e : Nat) (st : St V) :
    (runTeardownS g d e st).1 = runTeardown g d e st := by
  unfold runTeardownS runTeardown
  cases st.td e with
  | none => rfl
  | some p => exact runTdS_fst g _ _

theorem runTeardownS_srun (d : Bool) (e : Nat) (st : St V) :
    SPath g st (runTeardownS g d e st).1 (runTeardownS g d e st).2 := by
  unfold runTeardownS
  cases st.td e with
  | none => exact SRun.refl g st
  | some p => exact SRun.pre g (runTdS_srun g _ _) (fs g rfl rfl rfl rfl rfl)

/-- The changing writes of the function of `e` (step 6 of sec-updatereaction), in order: the
  recursion follows `execEff`. -/
def execEffW (e : Nat) : Eff V → List (Dep V) → List Nat → St V → List (HS V)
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

theorem execEffW_srun (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    SPath g st (execEff g e p acc ws st).1 (execEffW g e p acc ws st)
  | .done, _, _, st => SRun.refl g st
  | .throw, _, _, st => SRun.ofSame g (fs g rfl rfl rfl rfl rfl)
  | .read s k, acc, ws, st => by
    simp only [execEff, execEffW]
    exact SRun.pre g (execEffW_srun e _ _ _ _) ⟨⟨rfl, rfl, rfl, rfl⟩, fun a b h => getEff_known g a b h _ s⟩
  | .readU s k, acc, ws, st => by
    simp only [execEff, execEffW]
    exact SRun.pre g (execEffW_srun e _ _ _ _) ⟨⟨rfl, rfl, rfl, rfl⟩, fun a b h => getU_known g a b h _ s⟩
  | .write i v next, acc, ws, st => by
    simp only [execEff, execEffW]
    by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [ite_eq_left hv, setBy_self g e st i v hv]
      exact execEffW_srun e next _ _ _
    · rw [ite_eq_right hv]
      exact .uw i v hv (SRun.pre g (execEffW_srun e next _ _ _) (fs g rfl rfl rfl rfl rfl))

/-- The changing writes of the run of `e` (`runEff`). -/
def runEffW (e : Nat) (st : St V) : List (HS V) := execEffW g e (g.eff e) [] [] (runStart e st)

theorem runEffW_srun (e : Nat) (st : St V) : SPath g st (runEff g e st) (runEffW g e st) := by
  unfold runEff runEffW
  dsimp only
  have h0 := SRun.pre g (execEffW_srun g e (g.eff e) [] [] (runStart e st)) (a := st) (fs g rfl rfl rfl rfl rfl)
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0 ⊢
  obtain ⟨st3, acc, ws⟩ := r
  dsimp only at h0 ⊢
  split
  · exact SRun.post g h0 (link_fs g rfl rfl rfl rfl rfl)
  · refine SRun.post g h0 ?_
    have h3 : FSame g st3 (commitEff g e acc st3) := link_fs g rfl rfl rfl rfl rfl
    exact (h3.trans g (selfInvalIf_fs g e acc ws (commitEff g e acc st3))).trans g
      ((recheck_fs g e _).trans g (fs g rfl rfl rfl rfl rfl))

/-! ### Destroying effects -/

/-- `destroyTail` (steps 3 to 6 of sec-destroyeffect) with the log of the reads of the teardown. -/
def destroyTailS (e : Nat) (st : St V) : St V × List (HS V) :=
  let r := runTeardownS g true e
    { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true }
  ({ r.1 with ev := r.1.ev ++ [.destroy e], kidsGen := fset r.1.kidsGen e (r.1.kidsGen e + 1) }, r.2)

theorem destroyTailS_fst (e : Nat) (st : St V) : (destroyTailS g e st).1 = destroyTail g e st := by
  unfold destroyTailS destroyTail
  dsimp only
  rw [runTeardownS_fst]

theorem destroyTailS_srun (e : Nat) (st : St V) :
    SPath g st (destroyTailS g e st).1 (destroyTailS g e st).2 := by
  unfold destroyTailS
  dsimp only
  exact SRun.post g (SRun.pre g (runTeardownS_srun g true e _) (link_fs g rfl rfl rfl rfl rfl))
    (fs g rfl rfl rfl rfl rfl)

/-- DestroyEffect (sec-destroyeffect) with the log of the reads of the teardowns it calls,
  its descendants' first (step 2, sec-destroyeffectchildren). -/
def destroyS (e : Nat) (st : St V) : St V × List (HS V) :=
  let r := foldLS (fun a (x : {c // c ∈ children g e}) =>
    if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyS x.1 a else (a, []))
    (children g e).attach (st, [])
  ((destroyTailS g e r.1).1, r.2 ++ (destroyTailS g e r.1).2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem destroyS_eq (e : Nat) (st : St V) : destroyS g e st =
    (let r := foldLS (fun a (x : {c // c ∈ children g e}) =>
      if a.dead x.1 = false ∧ g.kind x.1 ≠ .root then destroyS g x.1 a else (a, []))
      (children g e).attach (st, [])
    ((destroyTailS g e r.1).1, r.2 ++ (destroyTailS g e r.1).2)) := by
  rw [destroyS]

theorem destroyS_fst : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (destroyS g e st).1 = destroy g e st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyS_eq, destroy_eq]
  dsimp only
  rw [destroyTailS_fst]
  congr 1
  rw [foldLS_fst _ (fun a (x : {c // c ∈ children g e}) =>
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

theorem destroyS_srun : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    SPath g st (destroyS g e st).1 (destroyS g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroyS_eq]
  dsimp only
  refine SRun.trans' g ?_ (destroyTailS_srun g e _)
  refine foldLS_srun g _ st _ (st, []) (SRun.refl g st) (fun a x _ => ?_)
  have := (mem_children g).mp x.2
  split
  · exact ih (g.nEff - x.1) (by omega) x.1 a rfl
  · exact SRun.refl g a

/-- `destroyKids` (sec-destroyeffectchildren, step 3 of sec-runeffect) with the log of the reads. -/
def destroyKidsS (P : Nat → Bool) (e : Nat) (st : St V) : St V × List (HS V) :=
  foldLS (fun a c => if a.dead c = false ∧ P c = true then destroyS g c a else (a, []))
    (children g e) (st, [])

theorem destroyKidsS_fst (P : Nat → Bool) (e : Nat) (st : St V) :
    (destroyKidsS g P e st).1 = destroyKids g P e st := by
  unfold destroyKidsS destroyKids
  apply foldLS_fst
  intro a c _
  split
  · exact destroyS_fst g _ c a rfl
  · rfl

theorem destroyKidsS_srun (P : Nat → Bool) (e : Nat) (st : St V) :
    SPath g st (destroyKidsS g P e st).1 (destroyKidsS g P e st).2 := by
  unfold destroyKidsS
  refine foldLS_srun g _ st _ (st, []) (SRun.refl g st) (fun a c _ => ?_)
  split
  · exact destroyS_srun g _ c a rfl
  · exact SRun.refl g a

/-! ### Creating and running effects -/

/-- `createStep` (sec-createeffect) with the log of the reads of the run of the child. -/
def createStepS (run : St V → St V × List (HS V)) (c : Nat) (st : St V) :
    St V × List (HS V) :=
  if st.dead c = true then
    if g.kind c = .user then ({ fresh c st with sched := (fresh c st).sched ++ [c] }, [])
    else run (fresh c st)
  else (st, [])

/-- `runBody` (steps 3 to 8 of sec-runeffect) with the log of the reads of the teardowns it calls:
  those of the destroyed children (step 3) and that of the effect (step 4). The function of the
  effect (`runEff`) calls no teardown. -/
def runBodyS (e : Nat) (st : St V) : St V × List (HS V) :=
  let r1 := destroyKidsS g (destroyable g e) e st
  let r2 := runTeardownS g false e r1.1
  let st3 := runEff g e r2.1
  let tdn := if st3.exc = true then none else g.teardown e (st3.effDeps e)
  ({ st3 with td := fset st3.td e tdn, ev := st3.ev ++ [.run e tdn.isSome],
              kidsGen := fset st3.kidsGen e (st3.kidsGen e + 1) },
    r1.2 ++ r2.2 ++ runEffW g e r2.1)

theorem runBodyS_fst (e : Nat) (st : St V) : (runBodyS g e st).1 = runBody g e st := by
  unfold runBodyS runBody
  dsimp only
  rw [destroyKidsS_fst, runTeardownS_fst]

theorem runBodyS_srun (e : Nat) (st : St V) :
    SPath g st (runBodyS g e st).1 (runBodyS g e st).2 := by
  unfold runBodyS
  dsimp only
  have h := ((destroyKidsS_srun g (destroyable g e) e st).trans g
    (runTeardownS_srun g false e _)).trans g (runEffW_srun g e _)
  exact SRun.post g h (fs g rfl rfl rfl rfl rfl)

/-- The boundary search (step 2 of sec-invokeerrorboundary) with the log of the reads of the
  teardowns of the content that the boundary destroys. -/
def boundaryUpS (a : Nat) (st : St V) : St V × List (HS V) :=
  if g.boundary a = true ∧ st.dead a = false then
    if st.effRan a = true then
      destroyKidsS g (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }
    else (st, [])
  else match g.parent a with
    | none => (st, [])
    | some p =>
      if _hp : p < a then
        if g.kind a = .root ∧ st.born a p ≠ st.kidsGen p then (st, []) else boundaryUpS p st
      else (st, [])
termination_by a

theorem boundaryUpS_both : ∀ (a : Nat) (st : St V),
    (boundaryUpS g a st).1 = boundaryUp g a st ∧
    SPath g st (boundaryUpS g a st).1 (boundaryUpS g a st).2 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUpS, boundaryUp]
  split
  · split
    · exact ⟨destroyKidsS_fst g _ a _,
        SRun.pre g (destroyKidsS_srun g _ a _) (fs g rfl rfl rfl rfl rfl)⟩
    · exact ⟨rfl, SRun.refl g st⟩
  · cases g.parent a with
    | none => exact ⟨rfl, SRun.refl g st⟩
    | some p =>
      dsimp only
      split
      · rename_i hp
        split
        · exact ⟨rfl, SRun.refl g st⟩
        · exact ih p hp st
      · exact ⟨rfl, SRun.refl g st⟩

/-- InvokeErrorBoundary (sec-invokeerrorboundary) with the log of the reads. -/
def invokeBoundaryS (a : Nat) (st : St V) : St V × List (HS V) :=
  if st.dead a = true then ({ st with exc := false }, []) else boundaryUpS g a st

theorem invokeBoundaryS_both (a : Nat) (st : St V) :
    (invokeBoundaryS g a st).1 = invokeBoundary g a st ∧
    SPath g st (invokeBoundaryS g a st).1 (invokeBoundaryS g a st).2 := by
  unfold invokeBoundaryS invokeBoundary
  split
  · exact ⟨rfl, SRun.ofSame g ((fs g rfl rfl rfl rfl rfl))⟩
  · exact boundaryUpS_both g a st

/-- HandleError (sec-handleerror) with the log of the reads. -/
def handleErrorS (e : Nat) (st : St V) : St V × List (HS V) :=
  if st.effRan e = false ∧ g.kind e ≠ .user then
    let r1 := destroyS g e { st with exc := false }
    match g.parent e with
    | none => ({ r1.1 with exc := true }, r1.2)
    | some p =>
      ((invokeBoundaryS g p { r1.1 with exc := true }).1,
        r1.2 ++ (invokeBoundaryS g p { r1.1 with exc := true }).2)
  else invokeBoundaryS g e st

theorem handleErrorS_both (e : Nat) (st : St V) :
    (handleErrorS g e st).1 = handleError g e st ∧
    SPath g st (handleErrorS g e st).1 (handleErrorS g e st).2 := by
  unfold handleErrorS handleError
  split
  · dsimp only
    have h1 := SRun.pre g (destroyS_srun g _ e { st with exc := false } rfl)
      (a := st) (fs g rfl rfl rfl rfl rfl)
    have f1 := destroyS_fst g _ e { st with exc := false } rfl
    generalize destroyS g e { st with exc := false } = r at h1 f1 ⊢
    obtain ⟨s1, l1⟩ := r
    dsimp only at h1 f1 ⊢
    rw [← f1]
    cases g.parent e with
    | none =>
      refine ⟨rfl, ?_⟩
      simpa using h1.trans g (SRun.ofSame g (a := s1) (b := { s1 with exc := true })
        (fs g rfl rfl rfl rfl rfl))
    | some p =>
      dsimp only
      refine ⟨(invokeBoundaryS_both g p _).1, ?_⟩
      have := h1.trans g ((SRun.ofSame g (a := s1) (b := { s1 with exc := true })
        (fs g rfl rfl rfl rfl rfl)).trans g (invokeBoundaryS_both g p _).2)
      simpa using this
  · exact invokeBoundaryS_both g e st

/-- RunEffect (sec-runeffect) of `e`, with the children that its run creates (sec-createeffect),
  and the log of the reads of every teardown called meanwhile. -/
def runEffectS (e : Nat) (st : St V) : St V × List (HS V) :=
  if st.dead e = true then (st, []) else
  let r1 := runBodyS g e st
  if r1.1.exc = true then ((handleErrorS g e r1.1).1, r1.2 ++ (handleErrorS g e r1.1).2) else
  let r2 := foldLS (fun a (x : {c // c ∈ children g e}) =>
    if a.exc = false ∧ a.dead e = false then createStepS g (runEffectS x.1) x.1 a else (a, []))
    (children g e).attach (r1.1, [])
  (r2.1, r1.2 ++ r2.2)
termination_by g.nEff - e
decreasing_by
  have := (mem_children g).mp x.2
  omega

theorem runEffectS_eq (e : Nat) (st : St V) : runEffectS g e st =
    (if st.dead e = true then (st, []) else
    let r1 := runBodyS g e st
    if r1.1.exc = true then ((handleErrorS g e r1.1).1, r1.2 ++ (handleErrorS g e r1.1).2) else
    let r2 := foldLS (fun a (x : {c // c ∈ children g e}) =>
      if a.exc = false ∧ a.dead e = false then createStepS g (runEffectS g x.1) x.1 a else (a, []))
      (children g e).attach (r1.1, [])
    (r2.1, r1.2 ++ r2.2)) := by
  rw [runEffectS]

theorem runEffectS_both : ∀ (n e : Nat) (st : St V), g.nEff - e = n →
    (runEffectS g e st).1 = runEffect g e st ∧
    SPath g st (runEffectS g e st).1 (runEffectS g e st).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [runEffectS_eq, runEffect_eq]
  by_cases hd : st.dead e = true
  · simp only [hd, ↓reduceIte, true_and]; exact SRun.refl g st
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rw [← runBodyS_fst g e st]
    by_cases hx : (runBodyS g e st).1.exc = true
    · simp only [hx, ↓reduceIte]
      exact ⟨(handleErrorS_both g e _).1,
        (runBodyS_srun g e st).trans g (handleErrorS_both g e _).2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      -- each child: the logged creation is the creation, and it is a logged path
      have hc : ∀ (a : St V) (x : {c // c ∈ children g e}),
          (createStepS g (runEffectS g x.1) x.1 a).1 = createStep g (runEffect g x.1) x.1 a ∧
          SPath g a (createStepS g (runEffectS g x.1) x.1 a).1
            (createStepS g (runEffectS g x.1) x.1 a).2 := by
        intro a x
        have := (mem_children g).mp x.2
        have ihc := ih (g.nEff - x.1) (by omega) x.1 (fresh x.1 a) rfl
        unfold createStepS createStep
        split
        · split
          · exact ⟨rfl, SRun.ofSame g ((fs g rfl rfl rfl rfl rfl))⟩
          · exact ⟨ihc.1, SRun.pre g ihc.2 (fresh_fs g x.1 a)⟩
        · exact ⟨rfl, SRun.refl g a⟩
      refine ⟨?_, ?_⟩
      · rw [foldLS_fst _ (fun a (x : {c // c ∈ children g e}) =>
          if a.exc = false ∧ a.dead e = false then createStep g (runEffect g x.1) x.1 a else a)]
        · apply foldl_congr_map (φ := fun x => x.1)
          · simp
          · intro a x; rfl
        · intro a x _
          split
          · exact (hc a x).1
          · rfl
      · refine (runBodyS_srun g e st).trans g ?_
        refine foldLS_srun g _ _ _ (_, []) (SRun.refl g _) (fun a x _ => ?_)
        split
        · exact (hc a x).2
        · exact SRun.refl g a

/-- Visiting an effect during a flush (step 2.e of sec-traverseeffecttree, step 1.d of
  sec-runusereffects) with the log of the reads. -/
def visitS (st : St V) (e : Nat) : St V × List (HS V) :=
  if st.exc = true then (st, []) else
  if st.live e = true then
    if (isDirtyEff g st e).1 = true then runEffectS g e (isDirtyEff g st e).2
    else ((isDirtyEff g st e).2, [])
  else (st, [])

theorem visitS_both (st : St V) (e : Nat) :
    (visitS g st e).1 = visit g st e ∧ SPath g st (visitS g st e).1 (visitS g st e).2 := by
  unfold visitS visit
  split
  · exact ⟨rfl, SRun.refl g st⟩
  · split
    · dsimp only
      split
      · have h := runEffectS_both g _ e (isDirtyEff g st e).2 rfl
        exact ⟨h.1, SRun.pre g h.2 (isDirtyEff_fs g st e)⟩
      · exact ⟨rfl, SRun.ofSame g ((isDirtyEff_fs g st e))⟩
    · exact ⟨rfl, SRun.refl g st⟩

theorem visitsS_both (l : List Nat) (st : St V) :
    (foldLS (visitS g) l (st, [])).1 = l.foldl (visit g) st ∧
    SPath g st (foldLS (visitS g) l (st, [])).1 (foldLS (visitS g) l (st, [])).2 :=
  ⟨foldLS_fst _ _ l _ (fun a x _ => (visitS_both g a x).1),
   foldLS_srun g _ st l _ (SRun.refl g st) (fun a x _ => (visitS_both g a x).2)⟩


end

end SvelteReactivity.Pkg07Reactivity02
