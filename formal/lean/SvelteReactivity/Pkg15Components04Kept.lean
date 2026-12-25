/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): an update of the props does
  not create a new instance of the child (component.props.live, component.mount.props).

  The instance of a child is an effect of the machine (the effect in which InstantiateComponent runs, with
  Untracking true), whose descendants are the effects of the child that read the props. `Kept g S st`
  says that the effects of `S`, an instance and its ancestors, exist, have no dependency and are not
  `dirty`. A flush, whatever it runs, does not create, run or destroy an effect of `S` (`flush_kept`), and
  neither does an assignment outside a reaction (`topRun_kept`); a run whose function is untracked gives
  no dependency (`untracked_no_deps`).

  Clause references: sec-instantiatecomponent, sec-flush, sec-destroyeffect, sec-isdirty.
-/
import SvelteReactivity.Pkg05DerivedEffects06Observed
import SvelteReactivity.Rows46FinReach

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteReactivity.Pkg05DerivedEffects06 (VB EffKeep Touched Fr No runTeardown_fr runTd_fr runEff_fr visit_seg set_fr)

set_option linter.unusedSectionVars false

section kept
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- The events `L` create, run and destroy no effect of `S` (sec-instantiatecomponent). -/
def Away (S : Nat → Prop) (L : List Event) : Prop :=
  ∀ x, S x → Event.create x ∉ L ∧ (∀ b, Event.run x b ∉ L) ∧ Event.destroy x ∉ L

theorem Away.nil {S : Nat → Prop} : Away S [] := fun _ _ => by simp

theorem Away.append {S : Nat → Prop} {L1 L2 : List Event} (h1 : Away S L1) (h2 : Away S L2) :
    Away S (L1 ++ L2) := by
  intro x hx
  obtain ⟨a1, a2, a3⟩ := h1 x hx
  obtain ⟨b1, b2, b3⟩ := h2 x hx
  simp_all

/-- `b` comes after `a`, with events that leave the effects of `S` alone (sec-instantiatecomponent). -/
def Ext (S : Nat → Prop) (a b : St V) : Prop := ∃ L, b.ev = a.ev ++ L ∧ Away S L

variable {g}

theorem Ext.refl {S : Nat → Prop} (a : St V) : Ext S a a := ⟨[], by simp, Away.nil⟩
theorem Ext.same {S : Nat → Prop} {a b : St V} (h : b.ev = a.ev) : Ext S a b := ⟨[], by simp [h], Away.nil⟩
theorem Ext.trans {S : Nat → Prop} {a b c : St V} (h1 : Ext S a b) (h2 : Ext S b c) : Ext S a c := by
  obtain ⟨L1, e1, a1⟩ := h1
  obtain ⟨L2, e2, a2⟩ := h2
  exact ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], a1.append a2⟩

theorem Ext.foldl {α : Type} {S : Nat → Prop} (f : St V → α → St V) : ∀ (l : List α) (st : St V),
    (∀ a x, x ∈ l → Ext S a (f a x)) → Ext S st (l.foldl f st)
  | [], st, _ => Ext.refl st
  | x :: l, st, h => (h st x (List.mem_cons_self ..)).trans
      (Ext.foldl f l _ (fun a y hy => h a y (List.mem_cons_of_mem _ hy)))

variable (g)

/-- A set of effects that has the parent of each of its effects, none of which is an error boundary: a
  component instance with all its ancestors (sec-instantiatecomponent). -/
structure Up (S : Nat → Prop) : Prop where
  parent : ∀ x p, S x → g.parent x = some p → S p
  boundary : ∀ x, S x → g.boundary x = false

variable {g} {S : Nat → Prop}

theorem Up.child (hS : Up g S) {e c : Nat} (he : ¬ S e) (hc : c ∈ children g e) : ¬ S c :=
  fun h => he (hS.parent c e h ((mem_children g).mp hc).2.2)

theorem runTeardown_ext (d : Bool) (e : Nat) (st : St V) : Ext S st (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact Ext.refl _
  · rename_i p _
    refine ⟨[.teardown e d], ?_, fun x _ => by simp⟩
    have := (runTd_fr g p { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }).ev
    simpa using this

theorem destroyTail_ext (e : Nat) (he : ¬ S e) (st : St V) : Ext S st (destroyTail g e st) := by
  unfold destroyTail
  dsimp only
  have h1 := runTeardown_ext (g := g) (S := S) true e
    { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true }
  have h0 : Ext S st { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } :=
    Ext.same rfl
  refine (h0.trans h1).trans ⟨[.destroy e], rfl, fun x hx => ?_⟩
  have : x ≠ e := fun h => he (h ▸ hx)
  simp [this]

theorem destroy_ext (hS : Up g S) : ∀ (n e : Nat), g.nEff - e = n → ¬ S e → ∀ st : St V, Ext S st (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hn he st
    rw [destroy_eq]
    refine Ext.trans (Ext.foldl _ _ _ (fun a c hc => ?_)) (destroyTail_ext e he _)
    obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
    split
    · exact ih (g.nEff - c) (by omega) c rfl (hS.child he hc) a
    · exact Ext.refl _

theorem destroyKids_ext (hS : Up g S) (Q : Nat → Bool) (e : Nat) (he : ¬ S e) (st : St V) :
    Ext S st (destroyKids g Q e st) := by
  refine Ext.foldl _ _ _ (fun a c hc => ?_)
  split
  · exact destroy_ext hS _ c rfl (hS.child he hc) a
  · exact Ext.refl _

theorem boundaryUp_ext (hS : Up g S) : ∀ (a : Nat) (st : St V), Ext S st (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro st
    rw [boundaryUp]
    split
    · rename_i hb
      split
      · refine Ext.trans (Ext.same (b := { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) }) rfl)
          (destroyKids_ext hS _ a (fun h => ?_) _)
        have := hS.boundary a h
        rw [hb.1] at this; cases this
      · exact Ext.refl _
    · split
      · exact Ext.refl _
      · split
        · split
          · exact Ext.refl _
          · exact ih _ (by assumption) st
        · exact Ext.refl _

theorem invokeBoundary_ext (hS : Up g S) (a : Nat) (st : St V) : Ext S st (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact Ext.same rfl
  · exact boundaryUp_ext hS a st

theorem handleError_ext (hS : Up g S) (e : Nat) (he : ¬ S e) (st : St V) : Ext S st (handleError g e st) := by
  unfold handleError
  split
  · have h1 : Ext S st (destroy g e { st with exc := false }) :=
      Ext.trans (Ext.same (b := { st with exc := false }) rfl) (destroy_ext hS _ e rfl he _)
    dsimp only
    split
    · exact h1.trans (Ext.same rfl)
    · exact (h1.trans (Ext.same (b := { destroy g e { st with exc := false } with exc := true }) rfl)).trans
        (invokeBoundary_ext hS _ _)
  · exact invokeBoundary_ext hS e st

theorem runBody_ext (hS : Up g S) (e : Nat) (he : ¬ S e) (st : St V) : Ext S st (runBody g e st) := by
  unfold runBody
  dsimp only
  have h1 := (destroyKids_ext hS (destroyable g e) e he st).trans (runTeardown_ext (g := g) false e _)
  have h2 : Ext S (runTeardown g false e (destroyKids g (destroyable g e) e st))
      (runEff g e (runTeardown g false e (destroyKids g (destroyable g e) e st))) :=
    Ext.same (by simpa using (runEff_fr g e (runTeardown g false e (destroyKids g (destroyable g e) e st))).ev)
  refine (h1.trans h2).trans ⟨[.run e _], rfl, fun x hx => ?_⟩
  have : x ≠ e := fun h => he (h ▸ hx)
  simp [this]

/-- RunEffect of an effect outside `S` leaves the effects of `S` alone (sec-runeffect). -/
theorem runEffect_ext (hS : Up g S) : ∀ (n e : Nat), g.nEff - e = n → ¬ S e → ∀ st : St V,
    Ext S st (runEffect g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e hn he st
    rw [runEffect_eq]
    split
    · exact Ext.refl _
    · have h1 := runBody_ext hS e he st
      split
      · exact h1.trans (handleError_ext hS e he _)
      · refine h1.trans (Ext.foldl _ _ _ (fun a c hc => ?_))
        obtain ⟨hc1, hc2, _⟩ := (mem_children g).mp hc
        have hcS := hS.child he hc
        have hf : Ext S a (fresh c a) := ⟨[.create c], rfl, fun x hx => by
          have : x ≠ c := fun h => hcS (h ▸ hx)
          simp [this]⟩
        split
        · unfold createStep
          split
          · split
            · exact hf.trans (Ext.same rfl)
            · exact hf.trans (ih (g.nEff - c) (by omega) c rfl hcS _)
          · exact Ext.refl _
        · exact Ext.refl _

variable (g)

/-- Every effect of `S` exists, has no dependency, and is not `dirty`; `VB`: the versions of the sources
  are not above WriteVersion (sec-reactivity-agent-state). -/
structure Kept (S : Nat → Prop) (st : St V) : Prop where
  vb : VB st
  dead : ∀ x, S x → st.dead x = false
  deps : ∀ x, S x → st.effDeps x = []
  clean : ∀ x, S x → st.effStatus x ≠ .dirty

variable {g}

theorem Kept.of_fr {L : List Event} {a b : St V} (h : Kept S a) (hf : Fr g No L a b) (hL : Away S L) : Kept S b := by
  have k : ∀ x, S x → EffKeep x a b := fun x hx =>
    hf.eff h.vb x (fun h => h) (h.dead x hx) (by
      rintro (⟨b, hb⟩ | hb)
      · exact (hL x hx).2.1 b hb
      · exact (hL x hx).2.2 hb)
  refine ⟨hf.vb h.vb, fun x hx => (k x hx).dead, fun x hx => by rw [(k x hx).deps]; exact h.deps x hx,
    fun x hx hd => ?_⟩
  rcases (k x hx).cause hd with hd | ⟨i, hi, _⟩
  · exact h.clean x hx hd
  · rw [h.deps x hx] at hi; simp [sigs] at hi

theorem Kept.congr {a b : St V} (h : Kept S a) (h1 : b.src = a.src) (h2 : b.ds = a.ds) (h3 : b.dead = a.dead)
    (h4 : b.effDeps = a.effDeps) (h5 : b.effStatus = a.effStatus) : Kept S b :=
  ⟨fun i => by rw [h1, h2]; exact h.vb i, fun x hx => by rw [h3]; exact h.dead x hx,
    fun x hx => by rw [h4]; exact h.deps x hx, fun x hx => by rw [h5]; exact h.clean x hx⟩

/-- An effect without dependencies that is not `dirty` is not dirty (sec-isdirty). -/
theorem Kept.not_dirty {st : St V} (h : Kept S st) {x : Nat} (hx : S x) : (isDirtyEff g st x).1 = false := by
  unfold isDirtyEff
  split
  · rfl
  · rename_i hs; exact absurd hs (h.clean x hx)
  · simp [h.deps x hx, checkDepsTop]

/-- `b` comes after `a`, the effects of `S` are kept, and were left alone in between (sec-instantiatecomponent). -/
def Stays (S : Nat → Prop) (a b : St V) : Prop := Kept S b ∧ Ext S a b

theorem visit_stays (hS : Up g S) (e : Nat) {st : St V} (h : Kept S st) : Stays S st (visit g st e) := by
  obtain ⟨L, hf, hL⟩ := visit_seg g st e
  have hA : Away S L := by
    rcases hL with rfl | ⟨_, hx, hl, hd⟩
    · exact Away.nil
    · have he : ¬ S e := fun he => by rw [h.not_dirty he] at hd; cases hd
      have : Ext S st (visit g st e) := by
        unfold visit
        rw [ite_eq_right (by simp [hx]), ite_eq_left hl]
        dsimp only
        rw [ite_eq_left hd]
        exact Ext.trans (Ext.same (by simpa using (Pkg05DerivedEffects06.isDirtyEff_fr g st e).ev))
          (runEffect_ext hS _ e rfl he _)
      obtain ⟨L', h1, h2⟩ := this
      rw [hf.ev] at h1
      rwa [List.append_cancel_left h1]
  exact ⟨h.of_fr hf hA, L, hf.ev, hA⟩

theorem visits_stay (hS : Up g S) : ∀ (l : List Nat) {st : St V}, Kept S st → Stays S st (l.foldl (visit g) st)
  | [], _, h => ⟨h, Ext.refl _⟩
  | e :: l, _, h => by
    obtain ⟨h1, x1⟩ := visit_stays hS e h
    obtain ⟨h2, x2⟩ := visits_stay hS l h1
    exact ⟨h2, x1.trans x2⟩

theorem step_stays (hS : Up g S) {st : St V} (h : Kept S st) : Stays S st (step g st) := by
  have hp : Stays S st (pass g st) := by
    obtain ⟨h1, x1⟩ := visits_stay hS (travList g) (h.congr (b := { st with sched := [], again := false }) rfl rfl rfl rfl rfl)
    exact ⟨h1, (Ext.same rfl).trans x1⟩
  unfold step
  dsimp only
  split
  · exact hp
  · split
    · exact ⟨hp.1.congr rfl rfl rfl rfl rfl, hp.2.trans (Ext.same rfl)⟩
    · unfold commit
      dsimp only
      obtain ⟨h1, x1⟩ := visits_stay hS (userRun g (pass g st))
        (hp.1.congr (b := { pass g st with prev := fun _ => none }) rfl rfl rfl rfl rfl)
      exact ⟨h1.congr rfl rfl rfl rfl rfl, hp.2.trans ((Ext.same rfl).trans (x1.trans (Ext.same rfl)))⟩

/-- The state with which a flush ends (sec-instantiatecomponent). -/
def endState : Outcome V → St V
  | .ok st => st
  | .depthExceeded st => st
  | .error st => st

theorem flushLoop_stays (hS : Up g S) : ∀ (n : Nat) {st : St V}, Kept S st → Stays S st (endState (flushLoop g n st))
  | 0, st, h => by unfold flushLoop; split <;> exact ⟨h, Ext.refl _⟩
  | n + 1, st, h => by
    unfold flushLoop
    split
    · exact ⟨h, Ext.refl _⟩
    · obtain ⟨h1, x1⟩ := step_stays hS h
      dsimp only
      split
      · exact ⟨h1, x1⟩
      · obtain ⟨h2, x2⟩ := flushLoop_stays hS n h1
        exact ⟨h2, x1.trans x2⟩

/-- **A flush creates no new instance (component.props.live, component.mount.props).** Let `S` be an
  instance and its ancestors, without dependencies. A flush, whatever it runs and however it ends,
  creates, runs and destroys no effect of `S`, and leaves `S` in the same condition for the next one. -/
theorem flush_kept (hS : Up g S) (n : Nat) {st : St V} (h : Kept S st) :
    Kept S (endState (flush g n st)) ∧ ∃ L, (endState (flush g n st)).ev = st.ev ++ L ∧ Away S L := by
  obtain ⟨h1, x1⟩ := flushLoop_stays hS n
    (h.congr (b := { st with flushing := true, tview := st.prev, mid := false, exc := false }) rfl rfl rfl rfl rfl)
  have hx := (Ext.same (S := S) (a := st) (b := { st with flushing := true, tview := st.prev, mid := false, exc := false }) rfl).trans x1
  unfold flush
  split <;> rename_i hf <;> rw [hf] at h1 hx <;>
    exact ⟨h1.congr rfl rfl rfl rfl rfl, hx.trans (Ext.same rfl)⟩

end kept

variable {P : Type} [DecidableEq P]

theorem topRun_stays {S : Nat → Prop} (g : Graph (SV P)) : ∀ (p : Eff (SV P)) {st : St (SV P)}, Kept S st →
    Stays S st (topRun g p st)
  | .done, _, h => ⟨h, Ext.refl _⟩
  | .throw, _, h => ⟨h, Ext.refl _⟩
  | .read s k, st, h => by
    have hw : VB { st with ds := (get g st.src s st.ds).1 } := fun i =>
      Nat.le_trans (h.vb i) (Pkg05DerivedEffects06.getU_wv g st.src [] s st.ds)
    obtain ⟨h1, x1⟩ := topRun_stays g (k (get g st.src s st.ds).2)
      (st := { st with ds := (get g st.src s st.ds).1 }) ⟨hw, h.dead, h.deps, h.clean⟩
    exact ⟨h1, (Ext.same rfl).trans x1⟩
  | .readU s k, st, h => by
    have hw : VB { st with ds := (get g st.src s st.ds).1 } := fun i =>
      Nat.le_trans (h.vb i) (Pkg05DerivedEffects06.getU_wv g st.src [] s st.ds)
    obtain ⟨h1, x1⟩ := topRun_stays g (k (get g st.src s st.ds).2)
      (st := { st with ds := (get g st.src s st.ds).1 }) ⟨hw, h.dead, h.deps, h.clean⟩
    exact ⟨h1, (Ext.same rfl).trans x1⟩
  | .write i v k, st, h => by
    obtain ⟨h1, x1⟩ := topRun_stays g k (h.of_fr (set_fr g st i v) Away.nil)
    exact ⟨h1, (Ext.same (by simpa using (set_fr g st i v).ev)).trans x1⟩

/-- An operation outside a reaction (an assignment of the parent) leaves the instance alone too. -/
theorem topRun_kept {S : Nat → Prop} (g : Graph (SV P)) (body : M P Unit) {st : St (SV P)} (h : Kept S st) :
    Kept S (topRun g (top body) st) ∧ ∃ L, (topRun g (top body) st).ev = st.ev ++ L ∧ Away S L :=
  topRun_stays g (top body) h

/-- **The run that creates an instance has no dependency (component.props.live).** InstantiateComponent
  runs with Untracking true: whatever quiet operations it performs, the creation of the props object
  and the reads of props by the instance script among them, the effect has no dependency after its
  run, so `Kept` holds of it. -/
theorem untracked_no_deps {α : Type} (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (m : M P α) (hm : Quiet m) (hge : g.eff e = react k (M.bind (untrack m) (fun _ => M.pure ())))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) : (runEff g e st).effDeps e = [] := by
  have h1 := react_run_deps g hv e k _ hge st h hc
  have h2 : ∀ (p : Prg (SV P) (Res P Unit)) (σ : Nat → SV P), p.NoGet →
      Prg.Act.tracked (p.exec g.srcEquals σ).2.1 = [] := by
    intro p
    induction p with
    | ret => intros; rfl
    | get => intro _ hn; exact hn.elim
    | peek i k ih => intro σ hn; simp only [Prg.exec, Prg.Act.tracked]; exact ih _ _ (hn _)
    | set i v k ih => intro σ hn; simp only [Prg.exec, Prg.Act.tracked]; exact ih _ hn
  have h3 : (M.bind (untrack m) (fun _ => (M.pure () : M P Unit)) (startRun k h)).NoGet := by
    unfold M.bind
    exact Prg.NoGet.bind (fun r => by cases r <;> trivial) _ (hm.untrack_noGet _)
  rw [h2 _ _ h3] at h1
  have : sigs ((runEff g e st).effDeps e) = [] := by rw [h1]; rfl
  simpa [sigs] using this

/-- **Where `Kept` holds.** In every reachable state of the machine, for effects that exist, have run with
  no dependency (`untracked_no_deps`), and are not `dirty` (the versions of the sources are never above
  WriteVersion there). -/
theorem kept_reachable {S : Nat → Prop} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)}
    (hx : SReach g st) (h1 : ∀ x, S x → st.dead x = false) (h2 : ∀ x, S x → st.effDeps x = [])
    (h3 : ∀ x, S x → st.effStatus x ≠ .dirty) : Kept S st :=
  ⟨(reachable_inv g hgr hrm (sreach_base hx)).1.srcVer, h1, h2, h3⟩

end SvelteReactivity.Pkg15Components04
