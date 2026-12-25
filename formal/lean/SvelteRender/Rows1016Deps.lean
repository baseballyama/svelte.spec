/-
  Annex D.6 (SvelteRender), rows 15 and 16 of the coverage table
  (sec-annex-d-render-rows-1016-deps): the teardowns that the effects of an instance tree hold on
  the reactivity machine of Annex D.1 when its user effects read signals.

  `SvelteRender/Rows1016Quiet.lean` proves that the operations of D.1 keep the instance tree
  `Settled`, but on the graph `graphOf` of `SvelteRender/LinkMachine.lean`, whose effects read no
  signal: there Set, Get and a flush cannot touch the tree. This file drops that assumption. On any
  graph of D.1 whose effect functions never throw and whose teardowns do not depend on what the
  run read, every state reached from the initial state by any sequence of the operations of D.1
  other than SuspendOwnedEffects (Set, Get, flushes with any round limit and any outcome,
  DestroyEffect and CreateEffect of a top-level effect, PauseEffect, ResumeEffect,
  ResumeOwnedEffects) satisfies `RanTd`: every effect that exists and has completed a run holds
  the teardown of its last run (step 8 of sec-runeffect), and no exception propagates. That
  includes the re-runs that Set causes: RunEffect calls the teardown (step 4) and stores the new
  one (step 8.c) within one operation. A flush of such a graph never ends with an unhandled
  exception (`ranTd_flush_not_error`).

  `graphOfD rs rd` is the graph of the rows of an instance tree (`rows`, sec-annex-d-render-link)
  in which each user effect `j` reads the sources `rd j` (an `$effect` that reads state,
  sec-createusereffect) and the other effects read nothing, with the same kinds, parents and
  teardowns as `graphOf`. `tree_ranTd` is the result for it.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-1016-deps).
-/
import SvelteRender.LinkDestroy
import SvelteReactivity.TraceProofs
import SvelteReactivity.RoundProofs

namespace SvelteRender.Deps1016

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {M : Type} [Inhabited M] [DecidableEq M]

/-! ## Effect functions that never throw -/

/-- An effect function that never throws (step 6 of sec-updatereaction completes normally): it
    reads, reads untracked and writes signals and returns. -/
inductive NoThrow : Eff M → Prop
  | done : NoThrow .done
  | read (s : Sig) (k : M → Eff M) : (∀ v, NoThrow (k v)) → NoThrow (.read s k)
  | readU (s : Sig) (k : M → Eff M) : (∀ v, NoThrow (k v)) → NoThrow (.readU s k)
  | write (i : Nat) (v : M) (next : Eff M) : NoThrow next → NoThrow (.write i v next)

/-- The state fields that decide `RanTd` for the effects that still exist after a step: an
    effect that exists afterwards existed before, with the same [[Teardown]] and the same
    [[HasRun]] (sec-reactivity-effect-records), and the exception that propagates is unchanged. -/
structure Keep (a b : St M) : Prop where
  live : ∀ j, b.dead j = false → a.dead j = false ∧ b.td j = a.td j ∧ b.effRan j = a.effRan j
  exc : b.exc = a.exc

theorem Keep.refl (a : St M) : Keep a a := ⟨fun _ h => ⟨h, rfl, rfl⟩, rfl⟩

theorem Keep.trans {a b c : St M} (h₁ : Keep a b) (h₂ : Keep b c) : Keep a c := by
  refine ⟨fun j hj => ?_, h₂.exc.trans h₁.exc⟩
  obtain ⟨d2, t2, r2⟩ := h₂.live j hj
  obtain ⟨d1, t1, r1⟩ := h₁.live j d2
  exact ⟨d1, t2.trans t1, r2.trans r1⟩

section
variable (g : Graph M)

/-- **Every effect that exists and has completed a run holds the teardown of its run** (step 8
    of sec-runeffect, reactivity.inv.teardown-once, reactivity.effect.teardown-before-rerun): the
    teardown that a run of `j` returns (`g.teardown j`, here independent of what the run read). -/
def RanTd (st : St M) : Prop :=
  ∀ j, st.dead j = false → st.effRan j = true → st.td j = g.teardown j []

theorem RanTd.keep {a b : St M} (h : RanTd g a) (k : Keep a b) : RanTd g b := by
  intro j hd hr
  obtain ⟨d, t, r⟩ := k.live j hd
  rw [t]; exact h j d (by rw [← r]; exact hr)

/-! ## The steps that keep the effects that exist -/

theorem set_exc (st : St M) (i : Nat) (v : M) : (SvelteReactivity.set g st i v).exc = st.exc := by
  unfold SvelteReactivity.set; split
  · rfl
  · simp [mark]

theorem set_keep (st : St M) (i : Nat) (v : M) : Keep st (SvelteReactivity.set g st i v) := by
  obtain ⟨a1, _, _, _, a5, _, _, a8, _⟩ := set_life g st i v
  exact ⟨fun j hj => ⟨by rw [← a1]; exact hj, by rw [a5], by rw [a8]⟩, set_exc g st i v⟩

theorem runTd_fields : ∀ (p : Eff M) (st : St M),
    (runTd g p st).dead = st.dead ∧ (runTd g p st).td = st.td ∧ (runTd g p st).effRan = st.effRan ∧
      (runTd g p st).exc = st.exc
  | .done, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .read s k, st => by simp only [runTd]; exact runTd_fields _ st
  | .readU s k, st => by simp only [runTd]; exact runTd_fields _ st
  | .throw, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .write i v next, st => by
    simp only [runTd]
    obtain ⟨b1, b2, b3, b4⟩ := runTd_fields next
      { SvelteReactivity.set g st i v with tview := fset (SvelteReactivity.set g st i v).tview i none }
    obtain ⟨a1, _, _, _, a5, _, _, a8, _⟩ := set_life g st i v
    exact ⟨b1.trans a1, b2.trans a5, b3.trans a8, b4.trans (set_exc g st i v)⟩

/-- RunTeardown (sec-runteardown) of `e` changes the [[Teardown]] of `e` only. -/
theorem runTeardown_fields (d : Bool) (e : Nat) (st : St M) :
    (runTeardown g d e st).dead = st.dead ∧ (∀ j, j ≠ e → (runTeardown g d e st).td j = st.td j) ∧
      (runTeardown g d e st).effRan = st.effRan ∧ (runTeardown g d e st).exc = st.exc := by
  unfold runTeardown
  split
  · exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩
  · obtain ⟨b1, b2, b3, b4⟩ := runTd_fields g _ { st with td := fset st.td e none, ev := st.ev ++ [.teardown e d] }
    exact ⟨b1, fun j hj => by rw [b2]; exact fset_ne _ _ hj, b3, b4⟩

/-- Steps 3 to 6 of DestroyEffect (sec-destroyeffect) keep the effects that still exist. -/
theorem destroyTail_keep (e : Nat) (st : St M) : Keep st (destroyTail g e st) := by
  unfold destroyTail
  obtain ⟨b1, b2, b3, b4⟩ := runTeardown_fields g true e
    ({ st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } : St M)
  refine ⟨fun j hj => ?_, b4⟩
  have hj' : (runTeardown g true e
      ({ st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds, dead := fset st.dead e true } : St M)).dead j = false := hj
  have hj2 : fset st.dead e true j = false := by rw [b1] at hj'; exact hj'
  have hne : j ≠ e := by intro h; subst h; simp at hj2
  rw [fset_ne _ _ hne] at hj2
  refine ⟨hj2, ?_, ?_⟩
  · show (runTeardown g true e _).td j = _
    rw [b2 j hne]
  · show (runTeardown g true e _).effRan j = _
    rw [b3]

/-- DestroyEffect (sec-destroyeffect, sec-destroyeffectchildren) keeps the effects that still
    exist. -/
theorem destroy_keep : ∀ (n e : Nat) (st : St M), g.nEff - e = n → Keep st (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  have hk : Keep st (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St M) => Keep st a) _ _ (Keep.refl st) (by
      intro b c hc hb
      dsimp only
      split
      · have := (mem_children g).mp hc
        exact hb.trans (ih (g.nEff - c) (by omega) c b rfl)
      · exact hb)
  exact hk.trans (destroyTail_keep g e _)

theorem destroyKids_keep (P : Nat → Bool) (e : Nat) (st : St M) : Keep st (destroyKids g P e st) := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St M) => Keep st a) _ _ (Keep.refl st) (by
    intro b c _ hb
    split
    · exact hb.trans (destroy_keep g _ c b rfl)
    · exact hb)

theorem destroyTop_keep (e : Nat) (st : St M) : Keep st (destroyTop g e st) := by
  unfold destroyTop; split
  · exact Keep.refl st
  · exact destroy_keep g _ e st rfl

/-- CreateEffect of a new effect (step 2 of sec-createeffect): it has not run, so `RanTd` holds
    for it vacuously. -/
theorem fresh_ranTd {st : St M} (h : RanTd g st) (c : Nat) :
    RanTd g (fresh c st) ∧ (fresh c st).exc = st.exc := by
  refine ⟨fun j hd hr => ?_, rfl⟩
  by_cases hj : j = c
  · subst hj; simp [fresh] at hr
  · simp only [fresh, fset_ne _ _ hj] at hd hr ⊢
    exact h j hd hr

theorem isDirtyEff_keep (st : St M) (e : Nat) : Keep st (isDirtyEff g st e).2 := by
  have hl := isDirtyEff_life g st e
  have hr : (isDirtyEff g st e).2.effRan = st.effRan := by
    unfold isDirtyEff
    split
    · rfl
    · rfl
    · repeat' (first | rfl | split | dsimp only)
  have ht : (isDirtyEff g st e).2.td = st.td := congrArg (fun x => x.2.2.2.2.1) hl
  refine ⟨fun j hj => ⟨by rw [← St.life_dead hl]; exact hj, by rw [ht], by rw [hr]⟩, isDirtyEff_exc g st e⟩

/-! ## RunEffect -/

theorem execEff_exc (e : Nat) : ∀ (p : Eff M), NoThrow p → ∀ (acc : List (Dep M)) (ws : List Nat) (st : St M),
    (execEff g e p acc ws st).1.exc = st.exc := by
  intro p hp
  induction hp with
  | done => intro _ _ _; rfl
  | read s k _ ih => intro acc ws st; simp only [execEff]; rw [ih]
  | readU s k _ ih => intro acc ws st; simp only [execEff]; rw [ih]
  | write i v next _ ih => intro acc ws st; simp only [execEff]; rw [ih]; exact set_exc g st i v

theorem scheduleEffect_exc (st : St M) (e : Nat) (s : Status) : (scheduleEffect st e s).exc = st.exc := rfl

theorem selfInval_exc (e : Nat) : ∀ (ws : List Nat) (st : St M), (selfInval e ws st).exc = st.exc
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval e ws (siStep e st i)).exc = _
    rw [selfInval_exc e ws]
    unfold siStep
    split
    · rfl
    · split <;> rfl

/-- UpdateReaction (steps 5 to 7 of sec-runeffect) of a function that does not throw raises no
    exception. -/
theorem runEff_exc (e : Nat) (st : St M) (hx : st.exc = false) (hn : NoThrow (g.eff e)) :
    (runEff g e st).exc = false := by
  unfold runEff
  have h0 := execEff_exc g e (g.eff e) hn [] [] (runStart e st)
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at h0
  have h0' : r.1.exc = false := by rw [h0]; exact hx
  dsimp only
  simp only [h0', Bool.false_eq_true, ↓reduceIte]
  show (recheck e _).exc = false
  unfold recheck
  have hs : (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)).exc = false := by
    unfold selfInvalIf; split
    · rw [selfInval_exc]; exact h0'
    · exact h0'
  split
  · exact hs
  · exact hs

/-- The hypotheses on the graph: no effect function throws, and the teardown that a run returns
    does not depend on what it read. -/
structure Hyp : Prop where
  noThrow : ∀ e, NoThrow (g.eff e)
  td : ∀ e acc, g.teardown e acc = g.teardown e []

variable {g}

/-- Steps 3 to 8 of RunEffect (sec-runeffect) of `e`: the children it destroys are destroyed,
    its teardown is called and replaced by the one its run returns, no exception propagates. -/
theorem runBody_ranTd (hg : Hyp g) {st : St M} (h : RanTd g st) (hx : st.exc = false) (e : Nat) :
    RanTd g (runBody g e st) ∧ (runBody g e st).exc = false := by
  unfold runBody
  dsimp only
  have k1 := destroyKids_keep g (destroyable g e) e st
  generalize destroyKids g (destroyable g e) e st = s1 at k1 ⊢
  obtain ⟨b1, b2, b3, b4⟩ := runTeardown_fields g false e s1
  generalize runTeardown g false e s1 = s2 at b1 b2 b3 b4 ⊢
  have hl := runEff_life g e s2
  have hx3 : (runEff g e s2).exc = false := runEff_exc g e s2 (by rw [b4, k1.exc]; exact hx) (hg.noThrow e)
  have hd3 := St.life_dead hl
  have ht3 : (runEff g e s2).td = s2.td := congrArg (fun x => x.2.2.2.2.1) hl
  refine ⟨fun j hd hr => ?_, hx3⟩
  simp only at hd hr ⊢
  by_cases hj : j = e
  · subst hj
    simp only [fset_same, hx3, Bool.false_eq_true, ite_false]
    exact hg.td j _
  · rw [fset_ne _ _ hj]
    rw [hd3, b1] at hd
    obtain ⟨d0, t0, r0⟩ := k1.live j hd
    have hr' : (runEff g e s2).effRan j = s1.effRan j := by
      rw [(runEff_frame g e s2 j hj).2, b3]
    rw [ht3, b2 j hj, t0]
    exact h j d0 (by rw [← r0, ← hr']; exact hr)

/-- **RunEffect keeps `RanTd`** (sec-runeffect, sec-createeffect): the run of `e`, and the runs of
    the children that it creates, recursively. -/
theorem runEffect_ranTd (hg : Hyp g) : ∀ (n e : Nat) (st : St M), g.nEff - e = n → RanTd g st →
    st.exc = false → RanTd g (runEffect g e st) ∧ (runEffect g e st).exc = false := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn h hx
  rw [runEffect_eq]
  split
  · exact ⟨h, hx⟩
  · obtain ⟨h1, hx1⟩ := runBody_ranTd hg h hx e
    simp only [hx1, Bool.false_eq_true, ↓reduceIte]
    refine foldl_induct (I := fun (a : St M) => RanTd g a ∧ a.exc = false) _ _ ⟨h1, hx1⟩ ?_
    intro a c hc ⟨ha, hax⟩
    have hmc := (mem_children g).mp hc
    split
    · unfold createStep
      split
      · obtain ⟨hf, hfx⟩ := fresh_ranTd g ha c
        split
        · exact ⟨fun j hd hr => hf j hd hr, by rw [← hax]; exact hfx⟩
        · exact ih (g.nEff - c) (by omega) c _ rfl hf (by rw [hfx]; exact hax)
      · exact ⟨ha, hax⟩
    · exact ⟨ha, hax⟩

/-- Visiting an effect during a flush (sec-traverseeffecttree, sec-runusereffects). -/
theorem visit_ranTd (hg : Hyp g) {st : St M} (h : RanTd g st) (hx : st.exc = false) (e : Nat) :
    RanTd g (visit g st e) ∧ (visit g st e).exc = false := by
  unfold visit
  split
  · exact ⟨h, hx⟩
  · split
    · have k := isDirtyEff_keep g st e
      have h2 := h.keep g k
      have hx2 : (isDirtyEff g st e).2.exc = false := by rw [k.exc]; exact hx
      dsimp only
      split
      · exact runEffect_ranTd hg _ e _ rfl h2 hx2
      · exact ⟨h2, hx2⟩
    · exact ⟨h, hx⟩

theorem foldl_visit_ranTd (hg : Hyp g) (l : List Nat) {st : St M} (h : RanTd g st) (hx : st.exc = false) :
    RanTd g (l.foldl (visit g) st) ∧ (l.foldl (visit g) st).exc = false :=
  foldl_induct (I := fun (a : St M) => RanTd g a ∧ a.exc = false) _ _ ⟨h, hx⟩
    (fun _ e _ ha => visit_ranTd hg ha.1 ha.2 e)

/-- One step of a flush (sec-processbatch steps 5 to 12). -/
theorem step_ranTd (hg : Hyp g) {st : St M} (h : RanTd g st) (hx : st.exc = false) :
    RanTd g (step g st) ∧ (step g st).exc = false := by
  have hp := foldl_visit_ranTd hg (travList g) (st := { st with sched := [], again := false })
    (fun j hd hr => h j hd hr) hx
  unfold step
  dsimp only
  have hp' : RanTd g (pass g st) ∧ (pass g st).exc = false := hp
  simp only [hp'.2, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨fun j hd hr => hp'.1 j hd hr, rfl⟩
  · unfold commit
    have hc := foldl_visit_ranTd hg (userRun g (pass g st)) (st := { pass g st with prev := fun _ => none })
      (fun j hd hr => hp'.1 j hd hr) hp'.2
    exact ⟨fun j hd hr => hc.1 j hd hr, hc.2⟩

/-- The state that an outcome of a flush ends in. -/
def ost : Outcome M → St M
  | .ok s => s
  | .depthExceeded s => s
  | .error s => s

theorem flushLoop_ranTd (hg : Hyp g) : ∀ (n : Nat) {st : St M}, RanTd g st → st.exc = false →
    RanTd g (ost (flushLoop g n st)) ∧ (ost (flushLoop g n st)).exc = false ∧
      ∀ s, flushLoop g n st ≠ .error s
  | 0, st, h, hx => by
    simp only [flushLoop]
    split
    · exact ⟨h, hx, fun _ h' => by cases h'⟩
    · exact ⟨h, hx, fun _ h' => by cases h'⟩
  | n + 1, st, h, hx => by
    simp only [flushLoop]
    split
    · exact ⟨h, hx, fun _ h' => by cases h'⟩
    · obtain ⟨h1, hx1⟩ := step_ranTd hg h hx
      simp only [hx1, Bool.false_eq_true, ↓reduceIte]
      exact flushLoop_ranTd hg n h1 hx1

/-- **A flush keeps `RanTd` and never ends with an unhandled exception** (sec-flush,
    sec-flushbatch, reactivity.error.effect-no-boundary): with any round limit, whether it
    completes or reaches the limit (batch.depth-exceeded). -/
theorem flush_ranTd (hg : Hyp g) (n : Nat) {st : St M} (h : RanTd g st) :
    RanTd g (ost (flush g n st)) ∧ (ost (flush g n st)).exc = false ∧ ∀ s, flush g n st ≠ .error s := by
  obtain ⟨h1, hx1, hne⟩ := flushLoop_ranTd hg n
    (st := { st with flushing := true, tview := st.prev, mid := false, exc := false })
    (fun j hd hr => h j hd hr) rfl
  unfold flush
  split
  · rename_i s hs
    rw [hs] at h1 hx1
    exact ⟨fun j hd hr => h1 j hd hr, hx1, fun _ h' => by cases h'⟩
  · rename_i s hs
    rw [hs] at h1 hx1
    exact ⟨fun j hd hr => h1 j hd hr, hx1, fun _ h' => by cases h'⟩
  · rename_i s hs
    exact absurd hs (hne s)

/-- ResumeEffect (sec-resumeeffect) changes [[Inert]], the paused roots and the schedule only. -/
theorem resumeRec_keep (top : Nat) : ∀ (n e : Nat) (st : St M), g.nEff - e = n →
    Keep st (resumeRec g top e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [resumeRec_eq]
  split
  · exact Keep.refl st
  · have h0 : Keep st (if st.inert e = true then
          (if (({ st with inert := fset st.inert e false } : St M).effStatus e ≠ .clean ∧
              ({ st with inert := fset st.inert e false } : St M).dead e = false ∧ e < g.nEff) then
            scheduleEffect ({ st with inert := fset st.inert e false } : St M) e .maybeDirty
          else ({ st with inert := fset st.inert e false } : St M))
        else st) := by
      split
      · split
        · exact ⟨fun _ hj => ⟨hj, rfl, rfl⟩, rfl⟩
        · exact ⟨fun _ hj => ⟨hj, rfl, rfl⟩, rfl⟩
      · exact Keep.refl st
    refine foldl_induct (I := fun (a : St M) => Keep st a) _ _ h0 ?_
    intro a c hcm ha
    have := (mem_children g).mp hcm
    exact ha.trans (ih (g.nEff - c) (by omega) c a rfl)

/-! ## The operations of the machine -/

/-- The operations of the machine of Annex D.1 (the constructors of `Reachable`) other than
    SuspendOwnedEffects: Set (sec-set), Get outside any reaction (sec-get), a flush with a round
    limit (sec-flush), DestroyEffect from outside a flush (sec-destroyeffect), CreateEffect of a
    top-level effect (sec-createeffect), PauseEffect (sec-pauseeffect), ResumeEffect
    (sec-resumeeffect) and ResumeOwnedEffects (sec-resumeownedeffects). -/
inductive DOp (M : Type) where
  | set (i : Nat) (v : M)
  | get (s : Sig)
  | flush (n : Nat)
  | destroy (e : Nat)
  | createTop (e : Nat)
  | pause (e : Nat)
  | resume (e : Nat)
  | resumeOwned (e : Nat)

variable (g)

/-- The state after an operation; a flush keeps the state it ends in, whatever its outcome. -/
def DOp.run : DOp M → St M → St M
  | .set i v, st => SvelteReactivity.set g st i v
  | .get s, st => { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
  | .flush n, st => ost (SvelteReactivity.flush g n st)
  | .destroy e, st => destroyTop g e st
  | .createTop e, st => SvelteReactivity.createTop g e st
  | .pause e, st => SvelteReactivity.pause g e st
  | .resume e, st => SvelteReactivity.resume g e st
  | .resumeOwned e, st => SvelteReactivity.resumeOwned g e st

variable {g}

theorem flush_reach {st : St M} (h : Reachable g st) (n : Nat) : Reachable g (ost (flush g n st)) := by
  cases hf : flush g n st with
  | ok s => exact .flushOk n h hf
  | depthExceeded s => exact .flushDepth n h hf
  | error s => exact .flushError n h hf

/-- One operation keeps `RanTd` and the absence of a propagating exception (sec-set, sec-get,
    sec-flush, sec-destroyeffect, sec-createeffect, sec-pauseeffect, sec-resumeeffect,
    sec-resumeownedeffects). -/
theorem dop_ranTd (hg : Hyp g) {st : St M} (h : RanTd g st) (hx : st.exc = false) (o : DOp M) :
    RanTd g (o.run g st) ∧ (o.run g st).exc = false := by
  cases o with
  | set i v =>
    have k := set_keep g st i v
    exact ⟨h.keep g k, by rw [DOp.run, k.exc]; exact hx⟩
  | get s => exact ⟨fun j hd hr => h j hd hr, hx⟩
  | flush n => exact ⟨(flush_ranTd hg n h).1, (flush_ranTd hg n h).2.1⟩
  | destroy e =>
    have k := destroyTop_keep g e st
    exact ⟨h.keep g k, by rw [DOp.run, k.exc]; exact hx⟩
  | createTop e =>
    simp only [DOp.run, SvelteReactivity.createTop]
    split
    · obtain ⟨hf, hfx⟩ := fresh_ranTd g h e
      exact ⟨fun j hd hr => hf j hd hr, by rw [← hx]; exact hfx⟩
    · exact ⟨h, hx⟩
  | pause e =>
    simp only [DOp.run, SvelteReactivity.pause]
    split
    · exact ⟨h, hx⟩
    · obtain ⟨I, h1, _⟩ := pauseRec_shape g _ e { st with paused := fset st.paused e true } rfl
      rw [h1]
      exact ⟨fun j hd hr => h j hd hr, hx⟩
  | resume e =>
    have k := resumeRec_keep (g := g) e _ e { st with paused := fset st.paused e false } rfl
    have k' : Keep st (SvelteReactivity.resume g e st) :=
      (show Keep st ({ st with paused := fset st.paused e false } : St M) from
        ⟨fun _ hj => ⟨hj, rfl, rfl⟩, rfl⟩).trans k
    exact ⟨h.keep g k', by rw [DOp.run, k'.exc]; exact hx⟩
  | resumeOwned e =>
    simp only [DOp.run, SvelteReactivity.resumeOwned]
    split
    · obtain ⟨h1, _⟩ := runEffect_ranTd hg _ e st rfl h hx
      exact ⟨fun j hd hr => h1 j hd hr, rfl⟩
    · exact ⟨h, hx⟩

theorem dop_reach {st : St M} (h : Reachable g st) (o : DOp M) : Reachable g (o.run g st) := by
  cases o with
  | set i v => exact .set i v h
  | get s => exact .get s h
  | flush n => exact flush_reach h n
  | destroy e => exact .destroy e h
  | createTop e => exact .createTop e h
  | pause e => exact .pause e h
  | resume e => exact .resume e h
  | resumeOwned e => exact .resumeOwned e h

theorem init_ranTd (vals : Nat → M) : RanTd g (init g vals) ∧ (init g vals).exc = false :=
  ⟨fun _ _ hr => by simp [init] at hr, rfl⟩

/-- **`RanTd` in every state reached from the initial state** (sec-reactivity-invariants, step 8
    of sec-runeffect, reactivity.inv.teardown-once, reactivity.effect.teardown-before-rerun,
    reactivity.error.effect-no-boundary): on a graph whose effect functions never throw and whose
    teardowns do not depend on what the run read, after any sequence of the operations of D.1 other
    than SuspendOwnedEffects, starting from the initial state (so including the flush of a mount
    and the flushes that re-run effects after Set), the state is reachable, every effect that
    exists and has completed a run holds the teardown of its last run, and no exception
    propagates. -/
theorem dops_ranTd (hg : Hyp g) (vals : Nat → M) : ∀ (os : List (DOp M)),
    let st := os.foldl (fun a o => o.run g a) (init g vals)
    Reachable g st ∧ RanTd g st ∧ st.exc = false := by
  intro os
  suffices H : ∀ (os : List (DOp M)) (st : St M), Reachable g st → RanTd g st → st.exc = false →
      let st' := os.foldl (fun a o => o.run g a) st
      Reachable g st' ∧ RanTd g st' ∧ st'.exc = false from
    H os _ (.init vals) (init_ranTd vals).1 (init_ranTd vals).2
  intro os
  induction os with
  | nil => intro st hr h hx; exact ⟨hr, h, hx⟩
  | cons o os ih =>
    intro st hr h hx
    obtain ⟨h1, hx1⟩ := dop_ranTd hg h hx o
    exact ih _ (dop_reach hr o) h1 hx1

/-- **A flush never ends with an unhandled exception** (reactivity.error.effect-no-boundary): in
    every state of `dops_ranTd`, a flush with any round limit completes or reaches the limit. -/
theorem ranTd_flush_not_error (hg : Hyp g) (vals : Nat → M) (os : List (DOp M)) (n : Nat) (s : St M) :
    flush g n (os.foldl (fun a o => o.run g a) (init g vals)) ≠ .error s := by
  obtain ⟨_, h, hx⟩ := dops_ranTd hg vals os
  exact (flush_ranTd hg n h).2.2 s

end

/-! ## The instance tree with user effects that read signals -/

open SvelteRender.Link

/-- A function that reads the sources `is` in order and returns (Get, sec-get, of each source):
    the function of an `$effect` that reads state (sec-createusereffect). -/
def readsP : List Nat → Eff M
  | [] => .done
  | i :: is => .read (.src i) (fun _ => readsP is)

theorem readsP_noThrow : ∀ is : List Nat, NoThrow (readsP (M := M) is)
  | [] => .done
  | _ :: is => .read _ _ (fun _ => readsP_noThrow is)

/-- The graph of the rows of an instance tree (`rows`, sec-annex-d-render-link) in which user
    effect `j` reads the sources `rd j` and the other effects read nothing; the kinds, parents and
    teardowns are those of `graphOf` (sec-reactivity-effect-records, sec-createeffect,
    sec-runeffect, sec-createusereffect). -/
def graphOfD (rs : List Row) (rd : Nat → List Nat) : Graph M where
  fn := fun _ => .pure default
  eff := fun e => if (rowAt rs e).kind = .user then readsP (rd e) else .done
  nEff := rs.length
  parent := fun e => (rowAt rs e).par
  kind := fun e => (rowAt rs e).kind
  teardown := fun e _ => if (rowAt rs e).td then some .done else Option.none

theorem graphOfD_hyp (rs : List Row) (rd : Nat → List Nat) : Hyp (graphOfD (M := M) rs rd) where
  noThrow e := by
    simp only [graphOfD]
    split
    · exact readsP_noThrow _
    · exact .done
  td _ _ := rfl

theorem graphOfD_teardown (rs : List Row) (rd : Nat → List Nat) (j : Nat) (acc : List (Dep M)) :
    (graphOfD (M := M) rs rd).teardown j acc = (graphOf rs : Graph M).teardown j [] := rfl

/-- **The teardowns of the instance tree when its user effects read signals** (sec-mount,
    sec-flush, sec-set, sec-runeffect step 8, sec-destroyeffect, sec-createeffect,
    sec-pauseeffect, sec-resumeeffect, sec-resumeownedeffects; lifecycle.onmount.cleanup,
    reactivity.inv.teardown-once, reactivity.effect.teardown-before-rerun): on the graph of an
    instance tree in which each user effect reads any sources, after any sequence of the operations
    of D.1 other than SuspendOwnedEffects from the initial state (the mount, flushes with any round
    limit, Sets that make the user effects run again, DestroyEffect of any effect, PauseEffect,
    ResumeEffect), every effect of the tree that exists and has completed a run holds the teardown
    of its row (`Settled` of `SvelteRender/LinkDestroy.lean` for the effects that have run), the
    state is reachable, no exception propagates and no flush from it ends with an unhandled
    exception. -/
theorem tree_ranTd {K V : Type} (effs : List (Comp.Eff K V)) (rd : Nat → List Nat) (vals : Nat → M)
    (os : List (DOp M)) :
    let g := (graphOfD (rows effs) rd : Graph M)
    let st := os.foldl (fun a o => o.run g a) (init g vals)
    Reachable g st ∧
      (∀ j, j < (rows effs).length → st.dead j = false → st.effRan j = true →
        st.td j = (graphOf (rows effs) : Graph M).teardown j []) ∧
      st.exc = false ∧ ∀ n s, flush g n st ≠ .error s := by
  intro g st
  obtain ⟨hr, h, hx⟩ := dops_ranTd (graphOfD_hyp (M := M) (rows effs) rd) vals os
  exact ⟨hr, fun j _ hd hran => h j hd hran, hx,
    fun n s => ranTd_flush_not_error (graphOfD_hyp (M := M) (rows effs) rd) vals os n s⟩

/-! ## Evaluated examples (not theorems)

A root effect with one user effect that reads source 0 and returns a teardown: after the mount,
Set of source 0 does not run anything by itself (sec-markreactions schedules the effect); the next
flush calls the teardown and runs the effect again (sec-runeffect steps 4 to 8); a flush with
round limit 0 ends with `effect_update_depth_exceeded` and runs nothing (batch.depth-exceeded);
`unmount` calls the teardown of the last run once (sec-destroyeffect). These `#guard` checks
evaluate the machine; they are not counted as theorems. -/

/-- The rows of the example: a root effect and one user effect with a teardown. -/
def exRows : List Row := [⟨.root, Option.none, false, Option.none⟩, ⟨.user, some 0, true, Option.none⟩]

/-- The events after the operations `os` on the example graph (sec-reactivity-effect-lifecycle). -/
def exEvs (os : List (DOp Nat)) : List Event :=
  (os.foldl (fun a o => o.run (graphOfD exRows (fun _ => [0])) a) (init (graphOfD exRows (fun _ => [0])) (fun _ => 0))).ev

#guard exEvs [.flush 3, .set 0 1] = [.create 0, .run 0 false, .create 1, .run 1 true]
#guard exEvs [.flush 3, .set 0 1, .flush 3] =
  [.create 0, .run 0 false, .create 1, .run 1 true, .teardown 1 false, .run 1 true]
#guard exEvs [.flush 3, .set 0 1, .flush 0] = [.create 0, .run 0 false, .create 1, .run 1 true]
#guard exEvs [.flush 3, .set 0 1, .flush 3, .destroy 0] =
  [.create 0, .run 0 false, .create 1, .run 1 true, .teardown 1 false, .run 1 true,
   .teardown 1 true, .destroy 1, .destroy 0]

end SvelteRender.Deps1016
