/-
  Annex D.1, package 07-reactivity-03: inert effects (PauseEffect, ResumeEffect).

  The machine is that of `Lifecycle.lean` with the flush of `Pkg05DerivedEffects06Flush.lean` (the user
  effects that a batch collected although they were clean included, `Q`), with [[Inert]], the paused
  subtrees and the effects owned by deriveds.

  * `pause_covers`, `resume_covers`: which effects PauseEffect makes inert and ResumeEffect makes not
    inert;
  * `inert_not_run` (req reactivity.effect.paused-not-run, req reactivity.inv.inert-resume);
  * `resume_schedules`, `resume_flush` (req reactivity.inv.inert-resume).

  Two runs of an inert effect that the algorithms make are outside `inert_not_run`: the first run of an
  effect created below an inert effect (step 5 of sec-createeffect; the theorem allows a run after a
  creation), and the run that ResumeOwnedEffects gives to an effect owned by a derived that is
  connected again (sec-resumeownedeffects), also if the effect is inert. The second is excluded by
  the hypothesis of `Later.resumeOwned`.

  Clause references: sec-pauseeffect, sec-resumeeffect, sec-traverseeffecttree, sec-runusereffects,
  sec-createeffect, sec-resumeownedeffects, sec-isdirty, sec-scheduleeffect.
-/
import SvelteReactivity.Pkg05DerivedEffects06Rounds

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (Fr No visitC userRunQ InFlush flushStart flushEnd flushDrop Touched)

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Events and states -/

/-- No run of `e` among the events. -/
def NR (e : Nat) (l : List Event) : Prop := ∀ t, Event.run e t ∉ l

/-- Effect `e` is destroyed (or does not exist) or inert. -/
def Off (st : St V) (e : Nat) : Prop := st.dead e = true ∨ st.inert e = true

/-- Since the events `ev0`, no run of `e`, which is still inert or destroyed. -/
def OffSt (e : Nat) (ev0 : List Event) (st : St V) : Prop := ∃ l, st.ev = ev0 ++ l ∧ NR e l ∧ Off st e

/-- Since the events `ev0`, a new effect was created in the place of `e`, and `e` did not run before. -/
def NewSt (e : Nat) (ev0 : List Event) (st : St V) : Prop :=
  ∃ a b, st.ev = ev0 ++ (a ++ Event.create e :: b) ∧ NR e a

/-- An operation that does not run `e` and does not make it live. -/
def Se (e : Nat) (a b : St V) : Prop := ∃ l, b.ev = a.ev ++ l ∧ NR e l ∧ (Off a e → Off b e)

theorem Se.refl (e : Nat) (a : St V) : Se e a a := ⟨[], by simp, by simp [NR], id⟩
theorem Se.trans {e : Nat} {a b c : St V} (h : Se e a b) (k : Se e b c) : Se e a c := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨m, k1, k2, k3⟩ := k
  refine ⟨l ++ m, by rw [k1, h1, List.append_assoc], fun t hm => ?_, k3 ∘ h3⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact h2 t hm
  · exact k2 t hm

/-- An operation that changes neither the events nor which effects are destroyed or inert. -/
theorem Se.same {e : Nat} {a b : St V} (h1 : b.ev = a.ev) (h2 : b.dead = a.dead) (h3 : b.inert = a.inert) : Se e a b :=
  ⟨[], by simp [h1], by simp [NR], fun h => by unfold Off at *; rw [h2, h3]; exact h⟩

theorem Se.life {e : Nat} {a b : St V} (h : b.life = a.life) : Se e a b :=
  Se.same (congrArg (fun x => x.2.2.2.2.2.2) h) (St.life_dead h) (St.life_inert h)

theorem OffSt.se {e : Nat} {ev0 : List Event} {a b : St V} (h : OffSt e ev0 a) (k : Se e a b) : OffSt e ev0 b := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨m, k1, k2, k3⟩ := k
  refine ⟨l ++ m, by rw [k1, h1, List.append_assoc], fun t hm => ?_, k3 h3⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact h2 t hm
  · exact k2 t hm

theorem NewSt.gr {e : Nat} {ev0 l : List Event} {a b : St V} (h : NewSt e ev0 a) (k : b.ev = a.ev ++ l) : NewSt e ev0 b := by
  obtain ⟨x, y, h1, h2⟩ := h
  exact ⟨x, y ++ l, by rw [k, h1]; simp, h2⟩

/-- The invariant: `e` has not run, unless it was created again. -/
def IN (e : Nat) (ev0 : List Event) (st : St V) : Prop := OffSt e ev0 st ∨ NewSt e ev0 st

theorem IN.se {e : Nat} {ev0 : List Event} {a b : St V} (h : IN e ev0 a) (k : Se e a b) : IN e ev0 b := by
  rcases h with h | h
  · exact .inl (h.se k)
  · exact .inr (h.gr k.choose_spec.1)

section
variable (g : Graph V) (e : Nat)

/-! ### Operations that run no effect -/

theorem runTd_se : ∀ (p : Eff V) (st : St V), Se e st (runTd g p st)
  | .done, st => Se.refl _ _
  | .read s k, st => runTd_se (k (viewVal g st s)) st
  | .readU s k, st => runTd_se (k (viewVal g st s)) st
  | .write i v next, st => by
    rw [runTd]
    refine Se.trans (b := set g st i v) (Se.life (set_life' g st i v)) ?_
    exact Se.trans (Se.same rfl rfl rfl) (runTd_se next _)
  | .throw, st => Se.refl _ _

theorem runTeardown_se (d : Bool) (x : Nat) (st : St V) : Se e st (runTeardown g d x st) := by
  unfold runTeardown; split
  · exact Se.refl _ _
  · refine Se.trans ?_ (runTd_se g e _ _)
    exact ⟨[.teardown x d], rfl, by simp [NR], id⟩

theorem destroyTail_se (x : Nat) (st : St V) : Se e st (destroyTail g x st) := by
  unfold destroyTail
  dsimp only
  refine Se.trans (b := { st with ds := linkEff g x (sigs (st.effDeps x)) [] st.ds, dead := fset st.dead x true }) ?_
    ((runTeardown_se g e true x _).trans ⟨[.destroy x], rfl, by simp [NR], id⟩)
  refine ⟨[], by simp, by simp [NR], fun h => ?_⟩
  unfold Off at *
  by_cases hx : e = x
  · subst hx; exact .inl (by simp)
  · simpa [fset_ne _ _ hx] using h

theorem destroy_se : ∀ (n x : Nat) (st : St V), g.nEff - x = n → Se e st (destroy g x st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x st hn
  rw [destroy_eq]
  refine Se.trans ?_ (destroyTail_se g e x _)
  unfold destroyKids
  refine foldl_induct (I := fun a => Se e st a) _ _ (Se.refl _ _) (fun a c hc h => ?_)
  split
  · have := (mem_children g).mp hc
    exact h.trans (ih _ (by omega) c a rfl)
  · exact h

theorem destroyKids_se (P : Nat → Bool) (x : Nat) (st : St V) : Se e st (destroyKids g P x st) := by
  unfold destroyKids
  refine foldl_induct (I := fun a => Se e st a) _ _ (Se.refl _ _) (fun a c _ h => ?_)
  split
  · exact h.trans (destroy_se g e _ c a rfl)
  · exact h

theorem boundaryUp_se : ∀ (a : Nat) (st : St V), Se e st (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st
  rw [boundaryUp]
  split
  · split
    · exact Se.trans (Se.same rfl rfl rfl) (destroyKids_se g e _ a _)
    · exact Se.refl _ _
  · split
    · exact Se.refl _ _
    · split
      · split
        · exact Se.refl _ _
        · rename_i h _; exact ih _ h st
      · exact Se.refl _ _

theorem invokeBoundary_se (a : Nat) (st : St V) : Se e st (invokeBoundary g a st) := by
  unfold invokeBoundary; split
  · exact Se.same rfl rfl rfl
  · exact boundaryUp_se g e a st

theorem handleError_se (x : Nat) (st : St V) : Se e st (handleError g x st) := by
  unfold handleError; split
  · have h := Se.trans (b := { st with exc := false }) (Se.same rfl rfl rfl) (destroy_se g e _ x _ rfl)
    dsimp only
    split
    · exact h.trans (Se.same rfl rfl rfl)
    · exact (h.trans (Se.same rfl rfl rfl)).trans (invokeBoundary_se g e _ _)
  · exact invokeBoundary_se g e x st

theorem runBody_se {x : Nat} (hx : x ≠ e) (st : St V) : Se e st (runBody g x st) := by
  unfold runBody
  dsimp only
  refine Se.trans (Se.trans (Se.trans (destroyKids_se g e (destroyable g x) x st) (runTeardown_se g e false x _))
    (Se.life (runEff_life g x _))) ?_
  exact ⟨[.run x _], rfl, by simp [NR, Ne.symm hx], id⟩

theorem fresh_se {c : Nat} (hc : c ≠ e) (st : St V) : Se e st (fresh c st) :=
  ⟨[.create c], rfl, by simp [NR], fun h => by
    unfold Off at *; simpa [fresh, fset_ne _ _ (Ne.symm hc)] using h⟩

/-! ### Runs -/

variable (ev0 : List Event)

theorem runEffect_new (x : Nat) {st : St V} (h : NewSt e ev0 st) : NewSt e ev0 (runEffect g x st) := by
  cases hd : st.dead x with
  | true => rw [runEffect_eq, ite_eq_left hd]; exact h
  | false => obtain ⟨L, h1, _⟩ := Pkg05DerivedEffects06.runEffect_seg g _ x st rfl hd; exact h.gr h1.ev

theorem fresh_new {st : St V} (h : OffSt e ev0 st) : NewSt e ev0 (fresh e st) := by
  obtain ⟨l, h1, h2, _⟩ := h
  exact ⟨l, [], by show st.ev ++ [_] = _; rw [h1]; simp, h2⟩

/-- RunEffect of another effect does not run `e`, except after creating it. -/
theorem runEffect_in : ∀ (n x : Nat) (st : St V), g.nEff - x = n → x ≠ e → IN e ev0 st → IN e ev0 (runEffect g x st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x st hn hx h
  rcases h with h | h
  case inr => exact .inr (runEffect_new g e ev0 x h)
  rw [runEffect_eq]
  split
  · exact .inl h
  · have h1 := h.se (runBody_se g e hx st)
    split
    · exact .inl (h1.se (handleError_se g e x _))
    · refine foldl_induct (I := fun a => IN e ev0 a) _ _ (.inl h1) (fun a c hc ha => ?_)
      split
      · unfold createStep
        split
        · have hf : IN e ev0 (fresh c a) := by
            by_cases hce : c = e
            · subst hce
              rcases ha with ha | ha
              · exact .inr (fresh_new c ev0 ha)
              · exact .inr (ha.gr (l := [.create c]) rfl)
            · exact ha.se (fresh_se e hce a)
          split
          · exact hf.se (Se.same rfl rfl rfl)
          · by_cases hce : c = e
            · refine .inr (runEffect_new g e ev0 c ?_)
              subst hce
              rcases ha with ha | ha
              · exact fresh_new c ev0 ha
              · exact ha.gr (l := [.create c]) rfl
            · have := (mem_children g).mp hc
              exact ih _ (by omega) c _ rfl hce hf
        · exact ha
      · exact ha

theorem visit_in (x : Nat) {st : St V} (h : IN e ev0 st) : IN e ev0 (visit g st x) := by
  rcases h with h | h
  · unfold visit; split
    · exact .inl h
    · split
      · rename_i hl
        have hx : x ≠ e := by
          rintro rfl
          obtain ⟨_, _, _, h | h⟩ := h <;> simp [St.live, h] at hl
        have h1 := h.se (Se.life (isDirtyEff_life g st x))
        dsimp only
        split
        · exact runEffect_in g e ev0 _ x _ rfl hx (.inl h1)
        · exact .inl h1
      · exact .inl h
  · obtain ⟨L, h1, _⟩ := Pkg05DerivedEffects06.visit_seg g st x
    exact .inr (h.gr h1.ev)

/-! ### Flushes -/

variable (Q : St V → List Nat)

theorem pass_in {st : St V} (h : IN e ev0 st) : IN e ev0 (pass g st) :=
  foldl_induct (I := fun a => IN e ev0 a) _ _ (h.se (Se.same rfl rfl rfl)) (fun _ x _ ha => visit_in g e ev0 x ha)

theorem commit_in {st : St V} (h : IN e ev0 st) : IN e ev0 (Pkg05DerivedEffects06.commit g Q st) := by
  unfold Pkg05DerivedEffects06.commit
  dsimp only
  refine IN.se (a := (userRunQ g Q st).foldl (visitC g (Pkg05DerivedEffects06.gen st)) { st with prev := fun _ => none })
    (foldl_induct (I := fun a => IN e ev0 a) _ _ (h.se (Se.same rfl rfl rfl)) (fun a x _ ha => ?_)) (Se.same rfl rfl rfl)
  unfold visitC; split
  · exact visit_in g e ev0 x ha
  · exact ha

theorem step_in {st : St V} (h : IN e ev0 st) : IN e ev0 (Pkg05DerivedEffects06.step g Q st) := by
  have h1 := pass_in g e ev0 h
  unfold Pkg05DerivedEffects06.step
  dsimp only
  split
  · exact h1
  · split
    · exact h1.se (Se.same rfl rfl rfl)
    · exact commit_in g e ev0 Q h1

theorem raise_in {st : St V} (h : IN e ev0 st) : IN e ev0 (Pkg05DerivedEffects06.raise g st) := by
  unfold Pkg05DerivedEffects06.raise; split
  · exact (h.se (Se.same rfl rfl rfl)).se (invokeBoundary_se g e _ _)
  · exact h.se (Se.same rfl rfl rfl)

/-- A flush, completed or ended by an exception or a limit, does not run `e`, except after creating it. -/
theorem flush_in (n k : Nat) {st : St V} (h : IN e ev0 st) : IN e ev0 (Pkg05DerivedEffects06.flush g Q n k st).state := by
  obtain ⟨s, h1, h2⟩ := Pkg05DerivedEffects06.flush_state g Q n k st
  have hs : IN e ev0 s := by
    clear h2
    induction h1 with
    | start => exact h.se (Se.same rfl rfl rfl)
    | step _ _ ih => exact step_in g e ev0 Q ih
    | raise _ _ ih => exact raise_in g e ev0 ih
    | stop _ _ ih => exact ih.se (Se.same rfl rfl rfl)
  rcases h2 with ⟨h2, _⟩ | h2 <;> rw [h2] <;> exact hs.se (Se.same rfl rfl rfl)

end

/-! ### PauseEffect and ResumeEffect -/

section
variable (g : Graph V)

/-- What ResumeEffect (sec-resumeeffect) changes: [[Inert]] of some effects becomes false, and those
  among them that are not clean are scheduled. -/
structure RS (a b : St V) : Prop where
  ev : b.ev = a.ev
  dead : b.dead = a.dead
  deps : b.effDeps = a.effDeps
  src : b.src = a.src
  ds : b.ds = a.ds
  failed : b.failed = a.failed
  susp : b.susp = a.susp
  held : b.held = a.held
  paused : b.paused = a.paused
  inert : ∀ x, a.inert x = false → b.inert x = false
  sched : ∀ x ∈ a.sched, x ∈ b.sched
  status : ∀ x, a.effStatus x ≠ .clean → b.effStatus x ≠ .clean
  woke : ∀ x, a.inert x = true → b.inert x = false → a.effStatus x ≠ .clean → a.dead x = false → x < g.nEff → x ∈ b.sched

theorem RS.refl (a : St V) : RS g a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h h' => by rw [h] at h'; cases h'⟩

variable {g} in
theorem RS.trans {a b c : St V} (h : RS g a b) (k : RS g b c) : RS g a c := by
  refine ⟨k.ev.trans h.ev, k.dead.trans h.dead, k.deps.trans h.deps, k.src.trans h.src, k.ds.trans h.ds, k.failed.trans h.failed,
    k.susp.trans h.susp, k.held.trans h.held, k.paused.trans h.paused, fun x hx => k.inert x (h.inert x hx), fun x hx => k.sched x (h.sched x hx),
    fun x hx => k.status x (h.status x hx), fun x h1 h2 h3 h4 h5 => ?_⟩
  cases hb : b.inert x with
  | false => exact k.sched x (h.woke x h1 hb h3 h4 h5)
  | true => exact k.woke x hb h2 (h.status x h3) (by rw [h.dead]; exact h4) h5

theorem resumeOne_rs (x : Nat) (st : St V) : RS g st (if st.inert x = true then
    (if (({ st with inert := fset st.inert x false } : St V).effStatus x ≠ .clean ∧
        ({ st with inert := fset st.inert x false } : St V).dead x = false ∧ x < g.nEff) then
      scheduleEffect { st with inert := fset st.inert x false } x .maybeDirty
    else { st with inert := fset st.inert x false }) else st) := by
  have hin : ∀ y, st.inert y = false → fset st.inert x false y = false := by
    intro y hy; by_cases h : y = x
    · subst h; simp
    · rw [fset_ne _ _ h]; exact hy
  split
  · split
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hin, fun y hy => List.mem_append_left _ hy, fun y hy => ?_, fun y h1 h2 _ _ _ => ?_⟩
      · by_cases h : y = x
        · subst h; simp only [scheduleEffect, fset_same]; split <;> simp
        · simp only [scheduleEffect, fset_ne _ _ h]; exact hy
      · by_cases h : y = x
        · subst h; simp [scheduleEffect]
        · simp only [scheduleEffect, fset_ne _ _ h] at h2; rw [h1] at h2; cases h2
    · rename_i hn
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hin, fun y hy => hy, fun y hy => hy, fun y h1 h2 h3 h4 h5 => ?_⟩
      by_cases h : y = x
      · subst h; exact absurd ⟨h3, h4, h5⟩ hn
      · simp only [fset_ne _ _ h] at h2; rw [h1] at h2; cases h2
  · exact RS.refl g st

theorem resumeRec_rs (top : Nat) : ∀ (n x : Nat) (st : St V), g.nEff - x = n → RS g st (resumeRec g top x st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x st hn
  rw [resumeRec_eq]
  split
  · exact RS.refl g st
  · refine foldl_induct (I := fun a => RS g st a) _ _ (resumeOne_rs g x st) (fun a c hc h => ?_)
    have := (mem_children g).mp hc
    exact h.trans (ih _ (by omega) c a rfl)

/-- `x` is `top`, or a descendant of `top` with no paused effect from there down to `x` (steps 2.a and 2.b
  of sec-resumeeffect: a subtree paused for its own reasons is left alone). -/
inductive Resumed (st : St V) (top : Nat) : Nat → Prop where
  | top : Resumed st top top
  | kid {p c : Nat} : Resumed st top p → c ∈ children g p → st.paused c = false → Resumed st top c

/-- `x` is `top`, or a descendant of `top` with no root effect from there down to `x` (step 2 of
  sec-pauseeffect). -/
inductive Paused (top : Nat) : Nat → Prop where
  | top : Paused top top
  | kid {p c : Nat} : Paused top p → c ∈ children g p → g.kind c ≠ .root → Paused top c

variable {g}

/-- **ResumeEffect** makes the effects of the subtree not inert, except those of subtrees that are paused for
  their own reasons. -/
theorem resume_covers {st : St V} {top x : Nat} (h : Resumed g st top x) : (resume g top st).inert x = false := by
  -- the traversal reaches `x`, from every state with the same paused effects
  have key : ∀ x, Resumed g st top x → ∃ s : St V, s.paused = fset st.paused top false ∧
      RS g (resumeRec g top x s) (resume g top st) := by
    intro x hx
    induction hx with
    | top => exact ⟨_, rfl, RS.refl g _⟩
    | @kid p c _ hc hp ih =>
      obtain ⟨s, h1, h2⟩ := ih
      have hnp : p = top ∨ s.paused p = false := by
        by_cases hpt : p = top
        · exact .inl hpt
        · right; rw [h1, fset_ne _ _ hpt]
          rename_i hrp
          cases hrp with
          | top => exact absurd rfl hpt
          | kid _ _ h => exact h
      rw [resumeRec_eq, ite_eq_right (by rintro ⟨h3, h4⟩; rcases hnp with h | h; exact h3 h; rw [h] at h4; cases h4)] at h2
      have h3 := foldl_facts (f := fun a c => resumeRec g top c a) (I := fun a => a.paused = fset st.paused top false)
        (F := fun b c => ∃ s : St V, s.paused = fset st.paused top false ∧ RS g (resumeRec g top c s) b)
        (fun b a a' _ ⟨s, i1, i2⟩ => ⟨s, i1, i2.trans (resumeRec_rs g top _ a b rfl)⟩) (children g p) _
        ((resumeOne_rs g p s).paused.trans h1)
        (fun b a _ hb => ⟨(resumeRec_rs g top _ a b rfl).paused.trans hb, b, hb, RS.refl g _⟩)
      obtain ⟨s', j1, j2⟩ := h3.2 c hc
      exact ⟨s', j1, j2.trans h2⟩
  obtain ⟨s, h1, h2⟩ := key x h
  refine h2.inert x ?_
  have hnp : ¬ (x ≠ top ∧ s.paused x = true) := by
    rintro ⟨h3, h4⟩
    cases h with
    | top => exact h3 rfl
    | kid _ _ hp => rw [h1, fset_ne _ _ h3, hp] at h4; cases h4
  rw [resumeRec_eq, ite_eq_right hnp]
  refine foldl_induct (I := fun a => a.inert x = false) _ _ ?_ (fun a c _ ha => (resumeRec_rs g top _ c a rfl).inert x ha)
  split
  · split <;> simp [scheduleEffect]
  · rename_i h; simpa using h

/-- **PauseEffect** makes the effect and its descendants inert, down to the root effects. -/
theorem pause_covers {st : St V} {top x : Nat} (hd : st.dead top = false) (h : Paused g top x) : (pause g top st).inert x = true := by
  unfold pause
  rw [ite_eq_right (by simp [hd])]
  generalize ({ st with paused := fset st.paused top true } : St V) = s0
  have mono : ∀ (c : Nat) (a : St V) (y : Nat), a.inert y = true → (pauseRec g c a).inert y = true := by
    intro c a y hy
    obtain ⟨I, h1, h2⟩ := pauseRec_shape g _ c a rfl
    rw [h1]; exact h2 y hy
  have key : ∀ x, Paused g top x → ∃ s : St V, ∀ y, (pauseRec g x s).inert y = true → (pauseRec g top s0).inert y = true := by
    intro x hx
    induction hx with
    | top => exact ⟨s0, fun _ h => h⟩
    | @kid p c _ hc hk ih =>
      obtain ⟨s, h1⟩ := ih
      have h3 := foldl_facts (f := fun a c => if g.kind c = .root then a else pauseRec g c a) (I := fun _ : St V => True)
        (F := fun b c => g.kind c = .root ∨ ∃ s : St V, ∀ y, (pauseRec g c s).inert y = true → b.inert y = true)
        (fun b a a' _ hF => by
          rcases hF with h | ⟨s, i⟩
          · exact .inl h
          · refine .inr ⟨s, fun y hy => ?_⟩
            split
            · exact i y hy
            · exact mono a b y (i y hy)) (children g p) { s with inert := fset s.inert p true } trivial
        (fun b a _ _ => ⟨trivial, by
          by_cases ha : g.kind a = .root
          · exact .inl ha
          · exact .inr ⟨b, fun y hy => by rw [ite_eq_right ha]; exact hy⟩⟩)
      rcases h3.2 c hc with h | ⟨s', i⟩
      · exact absurd h hk
      · exact ⟨s', fun y hy => h1 y (by rw [pauseRec_eq]; exact i y hy)⟩
  obtain ⟨s, h1⟩ := key x h
  refine h1 x ?_
  rw [pauseRec_eq]
  refine foldl_induct (I := fun a : St V => a.inert x = true) _ _ (by simp) (fun a c _ ha => ?_)
  split
  · exact ha
  · exact mono c a x ha

/-! ### An inert effect does not run -/

variable (g)

/-- The states that operations reach from `st0` without making `e` not inert: any operation of `Reach`, except
  a ResumeEffect that makes `e` not inert, and ResumeOwnedEffects of `e` itself
  (sec-resumeownedeffects: the reconnection of the derived that owns `e`). -/
inductive Later (e : Nat) (st0 : St V) : St V → Prop where
  | refl : Later e st0 st0
  | set {st : St V} (i : Nat) (v : V) : Later e st0 st → Later e st0 (set g st i v)
  | get {st : St V} (s : Sig) : Later e st0 st → Later e st0 { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
  | flush {st : St V} (Q : St V → List Nat) (n k : Nat) : Later e st0 st → Later e st0 (Pkg05DerivedEffects06.flush g Q n k st).state
  | destroy {st : St V} (x : Nat) : Later e st0 st → Later e st0 (destroyTop g x st)
  | createTop {st : St V} (x : Nat) : Later e st0 st → Later e st0 (createTop g x st)
  | pause {st : St V} (x : Nat) : Later e st0 st → Later e st0 (pause g x st)
  | resume {st : St V} (x : Nat) : Later e st0 st → (resume g x st).inert e = st.inert e → Later e st0 (resume g x st)
  | suspend {st : St V} (x : Nat) : Later e st0 st → Later e st0 (suspend g x st)
  | resumeOwned {st : St V} (x : Nat) : Later e st0 st → x ≠ e → Later e st0 (resumeOwned g x st)

variable {g}

/-- **An inert effect does not run** (req reactivity.effect.paused-not-run, req reactivity.inv.inert-resume): from a state in
  which `e` is inert (or destroyed), whatever sources are written and whatever flushes follow, no event is a
  run of `e` until a ResumeEffect makes it not inert, except a run of a new effect that was created
  in its place. The effect stays inert or is destroyed until then. -/
theorem inert_not_run {e : Nat} {st0 st : St V} (h0 : Off st0 e) (h : Later g e st0 st) :
    ∃ l, st.ev = st0.ev ++ l ∧ (∀ a b t, l = a ++ Event.run e t :: b → Event.create e ∈ a) ∧
      (Event.create e ∉ l → Off st e) := by
  have key : IN e st0.ev st := by
    induction h with
    | refl => exact .inl ⟨[], by simp, by simp [NR], h0⟩
    | set i v _ ih => exact ih.se (Se.life (set_life' g _ i v))
    | get s _ ih => exact ih.se (Se.same rfl rfl rfl)
    | flush Q n k _ ih => exact flush_in g e st0.ev Q n k ih
    | destroy x _ ih =>
      refine ih.se ?_
      unfold destroyTop; split
      · exact Se.refl _ _
      · exact destroy_se g e _ x _ rfl
    | createTop x _ ih =>
      unfold createTop; split
      · refine IN.se (a := fresh x _) ?_ (Se.same rfl rfl rfl)
        by_cases hx : x = e
        · subst hx
          rcases ih with ih | ih
          · exact .inr (fresh_new x _ ih)
          · exact .inr (ih.gr (l := [.create x]) rfl)
        · exact ih.se (fresh_se e hx _)
      · exact ih
    | pause x _ ih =>
      refine ih.se ?_
      unfold pause; split
      · exact Se.refl _ _
      · rename_i st _ _
        obtain ⟨I, h1, h2⟩ := pauseRec_shape g _ x { st with paused := fset st.paused x true } rfl
        rw [h1]
        refine ⟨[], by simp, by simp [NR], fun h => ?_⟩
        rcases h with h | h
        · exact .inl h
        · exact .inr (h2 e h)
    | resume x _ hi ih =>
      rename_i st _
      have r := resumeRec_rs g x _ x { st with paused := fset st.paused x false } rfl
      refine ih.se ⟨[], by simp [show (resume g x st).ev = st.ev from r.ev], by simp [NR], fun h => ?_⟩
      rcases h with h | h
      · exact .inl (by rw [show (resume g x st).dead = st.dead from r.dead]; exact h)
      · exact .inr (hi.trans h)
    | suspend x _ ih =>
      rename_i s1 _
      refine ih.se ?_
      unfold suspend; split
      · exact Se.refl _ _
      · split
        · exact Se.refl _ _
        · rename_i p _
          refine Se.trans ?_ (destroyKids_se g e _ x _)
          refine Se.trans (Se.trans (b := { s1 with td := fset s1.td x none, ev := s1.ev ++ [.suspend x] })
            ⟨[.suspend x], rfl, by simp [NR], id⟩ (runTd_se g e p _)) ?_
          exact Se.same rfl rfl rfl
    | resumeOwned x _ hx ih =>
      unfold resumeOwned; split
      · exact (runEffect_in g e _ _ x _ rfl hx ih).se (Se.same rfl rfl rfl)
      · exact ih
  rcases key with ⟨l, h1, h2, h3⟩ | ⟨a, b, h1, h2⟩
  · exact ⟨l, h1, fun a b t hl => absurd (by rw [hl]; simp) (h2 t), fun _ => h3⟩
  · refine ⟨_, h1, fun a' b' t hl => ?_, fun hc => absurd (by simp) hc⟩
    rcases List.append_eq_append_iff.mp hl with ⟨c, i1, i2⟩ | ⟨c, i1, i2⟩
    · cases c with
      | nil => simp at i2
      | cons y c => simp only [List.cons_append, List.cons.injEq] at i2; rw [i1, ← i2.1]; simp
    · cases c with
      | nil => simp at i2
      | cons y c =>
        simp only [List.cons_append, List.cons.injEq] at i2
        exact absurd (by rw [i1, ← i2.1]; simp) (h2 t)

/-! ### Resuming -/

/-- A signal that the last run of `e` read has changed: its version, or its value for the current values of the
  sources, is not the recorded one (a derived gets a new version when it is evaluated). -/
def Stale (g : Graph V) (st : St V) (e : Nat) : Prop :=
  ∃ d ∈ st.effDeps e, curVer st.src st.ds d.sig ≠ d.ver ∨ d.val ≠ trueVal g st.src d.sig

/-- **A resumed effect whose dependency changed is scheduled** (req reactivity.inv.inert-resume): in a reachable state in
  which the effect `e` is inert and a signal that its last run read has changed, a ResumeEffect that covers
  `e` makes it not inert, not clean, and scheduled in the current batch. (`failed`: the last run of `e`
  did not throw.) -/
theorem resume_schedules (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (hr : Pkg05DerivedEffects06.Reach g st) {top e : Nat} (he : e < g.nEff)
    (hi : st.inert e = true) (hd : st.dead e = false) (hf : e ∉ st.failed) (hc : Resumed g st top e) (hs : Stale g st e) :
    (resume g top st).live e = true ∧ (resume g top st).effStatus e ≠ .clean ∧ e ∈ (resume g top st).sched := by
  have hn : st.effStatus e ≠ .clean := by
    intro hcl
    obtain ⟨d, h1, h2⟩ := hs
    obtain ⟨h3, h4, h5, h6, _⟩ := Pkg05DerivedEffects06.reach_inv g hgr hrm hr
    obtain ⟨h7, h8⟩ := (h6.clean e he hd hcl hf).2 d h1
    refine h2.elim (fun h => h h7) (fun h => h ?_)
    rw [← h6.ghost e d h1 h7]
    cases hsg : d.sig with
    | src i => rfl
    | der j =>
      have := h3.ok_val hgr j (h8 j hsg)
      simp [curVal, trueVal, this]
  have r : RS g { st with paused := fset st.paused top false } (resume g top st) := resumeRec_rs g top _ top _ rfl
  have h1 := resume_covers hc
  refine ⟨?_, r.status e hn, r.woke e hi h1 hn hd he⟩
  unfold St.live; rw [show (resume g top st).dead = st.dead from r.dead, hd, h1]; rfl

/-- **No update is lost while an effect is inert** (req reactivity.inv.inert-resume): in the situation of `resume_schedules`, in the
  next flush that completes, `e` runs or is destroyed if a source that its last run read was written
  with a change while it was inert, or if a signal that it read has at the end of the flush another value
  than the one it read; if it neither runs nor is destroyed, every signal that its last run read has the
  value and the version that it read. -/
theorem resume_flush (hgr : g.Acyclic) (hrm : g.Std) {st s : St V} (hr : Pkg05DerivedEffects06.Reach g st) (hh : st.held = []) {top e : Nat}
    (hd : st.dead e = false) (hf : e ∉ st.failed) (hc : Resumed g st top e) {Q : St V → List Nat} {n k : Nat}
    (h : Pkg05DerivedEffects06.flush g Q n k (resume g top st) = .ok s) :
    ∃ L, s.ev = st.ev ++ L ∧
      (∀ d ∈ st.effDeps e, ∀ i, d.sig = .src i → d.ver < st.src.ver i → Touched e L) ∧
      (∀ d ∈ st.effDeps e, d.val ≠ trueVal g s.src d.sig → Touched e L) ∧
      (¬ Touched e L → s.effDeps e = st.effDeps e ∧
        ∀ d ∈ st.effDeps e, curVer s.src s.ds d.sig = d.ver ∧ d.val = trueVal g s.src d.sig) := by
  have r : RS g { st with paused := fset st.paused top false } (resume g top st) := resumeRec_rs g top _ top _ rfl
  have hi := Pkg05DerivedEffects06.reach_inv g hgr hrm (Pkg05DerivedEffects06.Reach.resume top hr)
  have hl : (resume g top st).live e = true := by
    unfold St.live; rw [show (resume g top st).dead = st.dead from r.dead, hd, resume_covers hc]; rfl
  have hf' : e ∉ (resume g top st).failed := by rw [show (resume g top st).failed = st.failed from r.failed]; exact hf
  have hdp : (resume g top st).effDeps = st.effDeps := r.deps
  unfold Pkg05DerivedEffects06.flush at h
  cases hs : Pkg05DerivedEffects06.flushLoop g Q k n (flushStart (resume g top st)) with
  | ok s' =>
    rw [hs] at h
    cases h
    obtain ⟨L, h1, h2⟩ := Pkg05DerivedEffects06.scheduled_runs_later g Q hgr hrm k n (st := flushStart (resume g top st))
      (InvF.start g hi) rfl (fun _ _ => (show (resume g top st).held = st.held from r.held).trans hh) hs
    obtain ⟨_, h3, h4⟩ := h2 e hl
    have h3' := h3 hf'
    have h4' := h4 hf'
    change (∀ d ∈ (resume g top st).effDeps e, ∀ i, d.sig = .src i → d.ver < (resume g top st).src.ver i → Touched e L) at h3'
    change ¬ Touched e L → s'.effDeps e = (resume g top st).effDeps e ∧
        ∀ d ∈ (resume g top st).effDeps e, curVer s'.src s'.ds d.sig = d.ver ∧ d.val = trueVal g s'.src d.sig at h4'
    rw [hdp] at h3' h4'
    rw [show (resume g top st).src = st.src from r.src] at h3'
    refine ⟨L, h1.trans (by show (resume g top st).ev ++ L = _; rw [show (resume g top st).ev = st.ev from r.ev]), h3', fun d hdm hv => ?_, h4'⟩
    exact Classical.byContradiction fun ht => hv ((h4' ht).2 d hdm).2
  | depthExceeded s' => rw [hs] at h; cases h
  | error s' => rw [hs] at h; cases h

end

end SvelteReactivity.Pkg07Reactivity03
