/-
  Annex D.6 (SvelteRender), package 13-transitions-10: what the runs of animations go through
  (animate.play): the task of the flush that requested them, the start when the delay has elapsed, the end
  after the duration, the end of a flush and an animation frame; and what ApplyAnimation does to the state
  (sec-applyanimation).
-/
import SvelteRender.Pkg13Transitions10Inv

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {P : Prog F} {H : Host F}

/-! ## The life of the run of an animation -/

/-- A run that finishes: aborted by its [[OnFinish]], without styles (sec-applyanimation step 7). -/
def finX (tm : Timing F) (now : F) (x : Run F) : Run F :=
  { x with phase := .fin tm now, aborted := true, styled := false }

/-- The task of step 6 of RunTransition for the run of an animation (sec-runtransition): the styles of
    `css(0, 1)` apply. -/
def beginX (x : Run F) : Run F :=
  if x.begun || x.aborted then x else { x with begun := true, styled := x.cfg.css }

/-- The run of an animation at the clock time `now` (sec-runtransition step 6.a.iii, sec-startrun steps 4, 5
    and 10): it starts at progress 0 when its delay has elapsed, and finishes when its duration has. -/
def advX (now : F) (x : Run F) : Run F :=
  if x.aborted then x
  else match x.phase with
    | .wait due => if now < due then x
      else if x.cfg.duration = 0 then finX (startTiming x.cfg 1 0 now) now x
      else { x with phase := .play (startTiming x.cfg 1 0 now), styled := x.cfg.css }
    | .play tm => if now < tm.endsAt then x else finX tm now x
    | .fin _ _ => x

theorem dur_eq (c : Config F) (s : F) : (startTiming c 1 0 s).dur = c.duration := by
  simp only [startTiming]
  rw [Motion.fabs_of_nonneg _ (by grind)]; grind

theorem endsAt_eq (c : Config F) (s : F) : (startTiming c 1 0 s).endsAt = s + c.duration := by
  simp only [Timing.endsAt, dur_eq]; rfl

/-- One step of the runs: the runs of animations are the same, but the run `r` is changed by `g`. -/
structure Step (P : Prog F) (r : Nat) (g : Run F → Run F) (S S' : St F) : Prop where
  inv : Inv P S'
  base : Base S S'
  runs : ∀ (q : Nat) (x : Run F), S.runs[q]? = some x → x.dir = none →
    S'.runs[q]? = some (if q = r then g x else x)
  back : ∀ (q : Nat) (y : Run F), S'.runs[q]? = some y → y.dir = none →
    ∃ x : Run F, S.runs[q]? = some x ∧ x.dir = none
  tick0 : ∀ x : Run F, S.runs[r]? = some x → x.dir = none → x.cfg.tick = true → x.begun = false →
    (g x).begun = true → (S.now, .tick r x.el 0) ∈ S'.log
  tick1 : ∀ x : Run F, S.runs[r]? = some x → x.dir = none → x.cfg.tick = true → x.done = false →
    (g x).done = true → (S.now, .tick r x.el 1) ∈ S'.log

theorem Trans.step {S S' : St F} (t : Trans P S S') (r : Nat) (g : Run F → Run F)
    (h : ∀ x : Run F, S.runs[r]? = some x → x.dir = none → g x = x) : Step P r g S S' := by
  refine ⟨t.1, t.2.1, ?_, fun q y e d => ⟨y, (t.2.2.runs q y d).1 e, d⟩,
    fun x e d _ h1 h2 => (by rw [h x e d, h1] at h2; cases h2),
    fun x e d _ h1 h2 => (by rw [h x e d, h1] at h2; cases h2)⟩
  intro q x e d
  rw [(t.2.2.runs q x d).2 e]
  split
  · rename_i c; subst c; rw [h x e d]
  · rfl

/-- Finishing the run `r` of an animation. -/
def finA (S : St F) (r : Nat) (x : Run F) (tm : Timing F) : St F :=
  let S₁ := S.setRun r (finX tm S.now)
  (if x.cfg.tick then S₁.add (.tick r x.el 1) else S₁).setAnim x.el none

theorem modify_modify (l : List (Run F)) (r : Nat) (f g : Run F → Run F) :
    (l.modify r f).modify r g = l.modify r (fun x => g (f x)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify]
  cases l[i]? with
  | none => rfl
  | some x => by_cases c : r = i <;> simp [c]

theorem finishRun_anim {S : St F} {r : Nat} {x : Run F} {tm : Timing F} (hx : S.runs[r]? = some x)
    (hd : x.dir = none) (ha : x.active = true) (hi : x.intro = true) (hp : x.phase = .play tm) :
    finishRun S r = finA S r x tm := by
  simp only [finishRun, hx, hp, ha, hd, finA, Run.target, hi, Bool.not_true, ite_true, Bool.false_eq_true,
    ite_false]
  cases x.cfg.tick <;> simp only [St.setRun, St.add, St.setAnim, abortRun, modify_modify, ite_true,
    Bool.false_eq_true, ite_false] <;> rfl

theorem startRun_anim {S : St F} {r : Nat} {x : Run F} (hx : S.runs[r]? = some x)
    (hd : x.dir = none) (ha : x.active = true) (hi : x.intro = true) (hc : x.cp = none) :
    startRun S r = if x.cfg.duration = 0 then finA S r x (startTiming x.cfg 1 0 S.now)
      else S.setRun r (fun y => { y with phase := .play (startTiming x.cfg 1 0 S.now), styled := y.cfg.css }) := by
  have ht : (1 : F) - 1 = 0 := by grind
  have ht' : x.target = 1 := by simp only [Run.target, hi, ite_true]
  simp only [startRun, hx, hd, hc, startsAt, abortOpt, Option.isSome_none, Bool.false_eq_true, ite_false, ht',
    ht, dur_eq]
  split
  · have hx' : (S.setRun r (fun y => { y with
        phase := .play (startTiming x.cfg 1 0 S.now), styled := y.cfg.css && !y.intro })).runs[r]? =
        some { x with phase := .play (startTiming x.cfg 1 0 S.now), styled := x.cfg.css && !x.intro } := by
      rw [getElem?_setRun, hx]; simp
    rw [finishRun_anim hx' hd ha hi rfl]
    simp only [finA, St.setRun, modify_modify]
    rfl
  · rfl

theorem later_finX {x : Run F} {tm : Timing F} (now : F) (h : ∀ t, x.tm = some t → t = tm) :
    Later x (finX tm now x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun t e => by rw [h t e]; rfl, fun _ => rfl⟩

theorem runOK_finX {x : Run F} {now s : F} (h : RunOK now x) (h1 : x.req + x.cfg.delay ≤ s) (h2 : s ≤ now)
    (h3 : (startTiming x.cfg 1 0 s).endsAt ≤ now) : RunOK now (finX (startTiming x.cfg 1 0 s) now x) := by
  refine ⟨h.intro, h.cp, h.active, h.delay, h.dur, h.req, ?_, ?_, ?_, fun _ => rfl, fun e => (by cases e), fun e => (by cases e)⟩
  · intro due e; cases e
  · intro t e; cases e; exact ⟨s, rfl, h1, h2⟩
  · intro t a e; cases e; exact ⟨rfl, h3, by grind⟩

/-- The run `r` of an animation finishes. -/
theorem step_finA {S : St F} (i : Inv P S) {r : Nat} {x : Run F} {s : F} (hx : S.runs[r]? = some x)
    (hd : x.dir = none) (ha : x.aborted = false) (hp : ∀ t, x.tm = some t → t = startTiming x.cfg 1 0 s)
    (h1 : x.req + x.cfg.delay ≤ s) (h2 : s ≤ S.now) (h3 : (startTiming x.cfg 1 0 s).endsAt ≤ S.now) :
    Step P r (finX (startTiming x.cfg 1 0 s) S.now) S (finA S r x (startTiming x.cfg 1 0 s)) := by
  have ok := i.run r x hx hd
  simp only [finA]
  have only : ∀ y, S.runs[r]? = some y → y = x := fun y e => by rw [hx] at e; cases e; rfl
  have L : ∀ y, S.runs[r]? = some y → Later y (finX (startTiming x.cfg 1 0 s) S.now y) :=
    fun y e => by cases only y e; exact later_finX _ hp
  have i1 : Inv P (S.setRun r (finX (startTiming x.cfg 1 0 s) S.now)) := inv_setRun i r _ L
    (fun y e _ => by cases only y e; exact runOK_finX ok h1 h2 h3)
  have b1 := base_setRun S r _ L
  have hx1 : (S.setRun r (finX (startTiming x.cfg 1 0 s) S.now)).runs[r]? =
      some (finX (startTiming x.cfg 1 0 s) S.now x) := by rw [getElem?_setRun, hx]; simp
  have r1 : ∀ (q : Nat) (y : Run F), S.runs[q]? = some y → y.dir = none →
      (S.setRun r (finX (startTiming x.cfg 1 0 s) S.now)).runs[q]? =
        some (if q = r then finX (startTiming x.cfg 1 0 s) S.now y else y) := by
    intro q y e _
    rw [getElem?_setRun, e]
    by_cases c : r = q
    · simp [c]
    · simp [c, Ne.symm c]
  have k1 : ∀ (q : Nat) (y : Run F), (S.setRun r (finX (startTiming x.cfg 1 0 s) S.now)).runs[q]? = some y →
      y.dir = none → ∃ x : Run F, S.runs[q]? = some x ∧ x.dir = none := by
    intro q y e d
    rw [getElem?_setRun] at e
    cases hq : S.runs[q]? with
    | none => rw [hq] at e; cases e
    | some z =>
      rw [hq] at e
      simp only [Option.map_some, Option.some.injEq] at e
      refine ⟨z, rfl, ?_⟩
      split at e <;> rw [← e] at d <;> exact d
  have a1 : (S.setRun r (finX (startTiming x.cfg 1 0 s) S.now)).anims = S.anims := rfl
  generalize S.setRun r (finX (startTiming x.cfg 1 0 s) S.now) = S1 at i1 b1 hx1 r1 k1 a1 ⊢
  have e2 : ∀ S2, S2 = (if x.cfg.tick then S1.add (.tick r x.el 1) else S1) →
      Inv P S2 ∧ Base S S2 ∧ S2.runs = S1.runs ∧ S2.anims = S1.anims ∧
        (x.cfg.tick = true → (S.now, .tick r x.el 1) ∈ S2.log) := by
    intro S2 h
    split at h <;> subst h
    · refine ⟨inv_add i1 _ ⟨_, hx1, fun _ => ⟨rfl, .inr ⟨_, rfl, ?_, ?_⟩⟩⟩, b1.trans (base_add S1 _ rfl), rfl, rfl,
        fun _ => by simp [St.add, b1.now]⟩
      · rw [b1.now, Motion.progress_end _ _ h3]; rfl
      · rw [b1.now]; exact h2
    · rename_i c; exact ⟨i1, b1, rfl, rfl, fun h => absurd h c⟩
  obtain ⟨i2, b2, q2, a2, t2⟩ := e2 _ rfl
  generalize (if x.cfg.tick then S1.add (.tick r x.el 1) else S1) = S2 at i2 b2 q2 a2 t2 ⊢
  refine ⟨inv_setAnim_none i2 x.el ?_, b2.trans (base_setAnim S2 _ _), ?_, ?_,
    fun y e _ _ h3 h4 => (by rw [finX, h3] at h4; cases h4),
    fun y e _ ht _ _ => by cases only y e; exact t2 ht⟩
  · intro q y e d he
    rw [q2] at e
    cases hy : y.aborted with
    | true => rfl
    | false =>
      have h4 := i1.recd q y e d hy
      rw [a1, he, i.recd r x hx hd ha] at h4
      cases h4
      rw [hx1] at e; cases e; cases hy
  · intro q y e d
    change S2.runs[q]? = _
    rw [q2]; exact r1 q y e d
  · intro q y e d
    change S2.runs[q]? = _ at e
    rw [q2] at e; exact k1 q y e d

theorem step_beginRun {S : St F} (i : Inv P S) (r : Nat) : Step P r beginX S (beginRun S r) := by
  simp only [beginRun]
  cases hx : S.runs[r]? with
  | none => exact (Trans.refl i).step r _ (fun x e _ => by rw [hx] at e; cases e)
  | some x =>
    simp only
    cases hb : (x.begun || x.aborted) with
    | true =>
      refine (Trans.refl i).step r _ (fun y e _ => ?_)
      rw [hx] at e; cases e; simp only [beginX, hb, ite_true]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have only : ∀ y, S.runs[r]? = some y → y = x := fun y e => by rw [hx] at e; cases e; rfl
      cases hd : x.dir with
      | some d =>
        have hd' : x.dir ≠ none := by rw [hd]; simp
        have t1 : Trans P S (S.setRun r (fun y => { y with
            begun := true, styled := (x.intro && x.cp.isNone) && y.cfg.css })) :=
          trans_setRun i r _ (fun y e => by
            cases only y e; exact ⟨hd', rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun e => e⟩)
        refine Trans.step ?_ r _ (fun y e h => by cases only y e; exact absurd h hd')
        split
        · obtain ⟨y, hy, h⟩ := t1.tr ⟨x, hx, hd'⟩
          exact t1.trans (trans_add t1.1 _ rfl ⟨y, hy, fun e => absurd e h⟩)
        · exact t1
      | none =>
        have ok := i.run r x hx hd
        simp only [Bool.or_eq_false_iff] at hb
        have ef : (fun y : Run F => { y with
            begun := true, styled := (x.intro && x.cp.isNone) && y.cfg.css }) =
            (fun y : Run F => { y with begun := true, styled := y.cfg.css }) := by
          funext y; simp [ok.intro, ok.cp]
        have hf : (x.intro && x.cp.isNone) = true := by simp [ok.intro, ok.cp]
        rw [ef]; simp only [hf, Bool.true_and]
        have L : ∀ y, S.runs[r]? = some y → Later y { y with begun := true, styled := y.cfg.css } :=
          fun y _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun e => e⟩
        have i1 : Inv P (S.setRun r (fun y => { y with begun := true, styled := y.cfg.css })) :=
          inv_setRun i r _ L (fun y e _ => by
            cases only y e
            refine ⟨ok.intro, ok.cp, ok.active, ok.delay, ok.dur, ok.req, ok.wait, ok.tm, ok.fin, ?_, fun _ _ => rfl, fun _ e => (by cases e)⟩
            intro e; rw [hb.2] at e; cases e)
        have b1 := base_setRun S r _ L
        have hx1 : (S.setRun r (fun y => { y with begun := true, styled := y.cfg.css })).runs[r]? =
            some { x with begun := true, styled := x.cfg.css } := by rw [getElem?_setRun, hx]; simp
        have fin : ∀ S2, Inv P S2 → Base S S2 →
            S2.runs = (S.setRun r (fun y => { y with begun := true, styled := y.cfg.css })).runs →
            (x.cfg.tick = true → (S.now, .tick r x.el 0) ∈ S2.log) → Step P r beginX S S2 := by
          intro S2 i2 b2 e2 t2
          refine ⟨i2, b2, ?_, ?_, fun y e _ ht _ _ => (by cases only y e; exact t2 ht), fun y e _ _ h3 h4 => ?_⟩
          · intro q y e _
            rw [e2, getElem?_setRun, e]
            by_cases c : r = q
            · subst c; cases only y e; simp [beginX, hb.1, hb.2]
            · simp [c, Ne.symm c]
          · intro q y e d
            rw [e2, getElem?_setRun] at e
            cases hq : S.runs[q]? with
            | none => rw [hq] at e; cases e
            | some z =>
              rw [hq] at e
              simp only [Option.map_some, Option.some.injEq] at e
              refine ⟨z, rfl, ?_⟩
              split at e <;> rw [← e] at d <;> exact d
          · simp only [beginX] at h4
            split at h4
            · rw [h3] at h4; cases h4
            · change y.done = true at h4; rw [h3] at h4; cases h4
        split
        · refine fin _ (inv_add i1 _ ⟨_, hx1, fun _ => ⟨rfl, .inl ⟨rfl, ?_⟩⟩⟩)
            (b1.trans (base_add _ _ rfl)) rfl (fun _ => by simp [St.add, St.setRun])
          exact (ok.nb hb.2 hb.1).symm
        · rename_i c; exact fin _ i1 b1 rfl (fun h => absurd h c)

theorem step_advance {S : St F} (i : Inv P S) (r : Nat) : Step P r (advX S.now) S (advance S r) := by
  simp only [advance]
  cases hx : S.runs[r]? with
  | none => exact (Trans.refl i).step r _ (fun x e _ => by rw [hx] at e; cases e)
  | some x =>
    simp only
    have only : ∀ y, S.runs[r]? = some y → y = x := fun y e => by rw [hx] at e; cases e; rfl
    have same : advX S.now x = x → Step P r (advX S.now) S S := fun h =>
      (Trans.refl i).step r _ (fun y e _ => by cases only y e; exact h)
    cases ha : x.aborted with
    | true => exact same (by simp only [advX, ha, ite_true])
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hd : x.dir with
      | some d =>
        have hd' : x.dir ≠ none := by rw [hd]; simp
        have t : ∀ S', Trans P S S' → Step P r (advX S.now) S S' := fun S' t =>
          t.step r _ (fun y e h => by cases only y e; exact absurd h hd')
        cases hp : x.phase with
        | wait due =>
          simp only
          split
          · exact t _ (Trans.refl i)
          · exact t _ (trans_startRun i r ⟨x, hx, hd', by simp only [Run.tm, hp]⟩)
        | play tm =>
          simp only
          split
          · exact t _ (Trans.refl i)
          · exact t _ (trans_finishRun i r ⟨x, hx, hd'⟩)
        | fin tm a => exact t _ (Trans.refl i)
      | none =>
        have ok := i.run r x hx hd
        have step_g : ∀ {g S'}, g x = advX S.now x → Step P r g S S' → Step P r (advX S.now) S S' := by
          intro g S' h st
          refine ⟨st.inv, st.base, fun q y e d => ?_, st.back,
            fun y e d ht h1 h2 => st.tick0 y e d ht h1 (by cases only y e; rw [h]; exact h2),
            fun y e d ht h1 h2 => st.tick1 y e d ht h1 (by cases only y e; rw [h]; exact h2)⟩
          rw [st.runs q y e d]
          split
          · rename_i c; subst c; cases only y e; rw [h]
          · rfl
        cases hp : x.phase with
        | wait due =>
          simp only
          have hdue := ok.wait due hp
          split
          · rename_i c; exact same (by simp only [advX, ha, hp, c, ite_true, Bool.false_eq_true, ite_false])
          · rename_i c
            have le : x.req + x.cfg.delay ≤ S.now := by rw [← hdue]; grind
            have ht : x.tm = none := by simp only [Run.tm, hp]
            rw [startRun_anim hx hd ok.active ok.intro ok.cp]
            split
            · rename_i d0
              refine step_g ?_ (step_finA i hx hd ha (s := S.now) (fun t e => (by rw [ht] at e; cases e)) le
                (by grind) (by rw [endsAt_eq, d0]; grind))
              simp only [advX, ha, hp, c, d0, ite_true, Bool.false_eq_true, ite_false]
            · rename_i d0
              have L : ∀ y, S.runs[r]? = some y → Later y { y with
                  phase := .play (startTiming x.cfg 1 0 S.now), styled := y.cfg.css } := fun y e => by
                cases only y e
                exact ⟨rfl, rfl, rfl, rfl, rfl, fun t e => (by rw [ht] at e; cases e), fun e => e⟩
              refine step_g (g := fun y => { y with
                  phase := .play (startTiming x.cfg 1 0 S.now), styled := y.cfg.css }) ?_
                ⟨inv_setRun i r _ L ?_, base_setRun S r _ L, ?_, ?_,
                  fun y _ _ _ h1 h2 => (by change y.begun = true at h2; rw [h1] at h2; cases h2),
                  fun _ _ _ _ _ h2 => by cases h2⟩
              · simp only [advX, ha, hp, c, d0, Bool.false_eq_true, ite_false]
              · intro y e _
                cases only y e
                refine ⟨ok.intro, ok.cp, ok.active, ok.delay, ok.dur, ok.req, fun _ e => (by cases e), ?_,
                  fun _ _ e => (by cases e), fun e => ?_, fun _ _ => rfl, ok.nb⟩
                · intro t e; cases e; exact ⟨S.now, rfl, le, by grind⟩
                · rw [ha] at e; cases e
              · intro q y e _
                rw [getElem?_setRun, e]
                by_cases c : r = q
                · simp [c]
                · simp [c, Ne.symm c]
              · intro q y e d
                rw [getElem?_setRun] at e
                cases hq : S.runs[q]? with
                | none => rw [hq] at e; cases e
                | some z =>
                  rw [hq] at e
                  simp only [Option.map_some, Option.some.injEq] at e
                  refine ⟨z, rfl, ?_⟩
                  split at e <;> rw [← e] at d <;> exact d
        | play tm =>
          simp only
          split
          · rename_i c; exact same (by simp only [advX, ha, hp, c, ite_true, Bool.false_eq_true, ite_false])
          · rename_i c
            obtain ⟨s, rfl, h1, h2⟩ := ok.tm tm (by simp only [Run.tm, hp])
            rw [finishRun_anim hx hd ok.active ok.intro hp]
            refine step_g ?_ (step_finA i hx hd ha (s := s) (fun t e => ?_) h1 h2 (by grind))
            · simp only [advX, ha, hp, c, Bool.false_eq_true, ite_false]
            · simp only [Run.tm, hp, Option.some.injEq] at e; exact e.symm
        | fin tm a => exact same (by simp only [advX, ha, hp, Bool.false_eq_true, ite_false])

/-- The runs in the order of their numbers: each run of an animation goes through its own step once. -/
theorem fold_steps (f : St F → Nat → St F) (g : Run F → Run F) (T : F)
    (h : ∀ S r, Inv P S → S.now = T → Step P r g S (f S r)) :
    ∀ (n : Nat) (S : St F), Inv P S → S.now = T →
      Inv P ((List.range n).foldl f S) ∧ Base S ((List.range n).foldl f S) ∧
      (∀ (q : Nat) (x : Run F), S.runs[q]? = some x → x.dir = none →
        ((List.range n).foldl f S).runs[q]? = some (if q < n then g x else x) ∧
        (q < n → x.cfg.tick = true → x.begun = false → (g x).begun = true →
          (T, .tick q x.el 0) ∈ ((List.range n).foldl f S).log) ∧
        (q < n → x.cfg.tick = true → x.done = false → (g x).done = true →
          (T, .tick q x.el 1) ∈ ((List.range n).foldl f S).log)) ∧
      ∀ (q : Nat) (y : Run F), ((List.range n).foldl f S).runs[q]? = some y → y.dir = none →
        ∃ x : Run F, S.runs[q]? = some x ∧ x.dir = none
  | 0, S, i, _ => ⟨i, Base.refl S, fun q x e _ => ⟨by simpa using e, by simp, by simp⟩, fun q y e d => ⟨y, by simpa using e, d⟩⟩
  | n + 1, S, i, hT => by
    obtain ⟨i1, b1, r1, k1⟩ := fold_steps f g T h n S i hT
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have st := h _ n i1 (b1.now.trans hT)
    refine ⟨st.inv, b1.trans st.base, ?_, ?_⟩
    · intro q x e d
      obtain ⟨e1, t0, t1⟩ := r1 q x e d
      obtain ⟨y, hy, l⟩ := b1.grow q x e
      rw [e1] at hy; cases hy
      have e2 := st.runs q _ e1 (l.dir.trans d)
      have keep : ∀ a, a ∈ ((List.range n).foldl f S).log →
          a ∈ (f ((List.range n).foldl f S) n).log := by
        intro a ha
        obtain ⟨L, hL, _⟩ := st.base.log
        rw [hL]; exact List.mem_append_left _ ha
      have hN : ((List.range n).foldl f S).now = T := b1.now.trans hT
      by_cases c : q = n
      · subst c
        simp only [Nat.lt_irrefl, ite_false] at e1
        simp only [Nat.lt_irrefl, ite_false, ite_true] at e2
        refine ⟨by simp [e2], fun _ h1 h2 h3 => ?_, fun _ h1 h2 h3 => ?_⟩
        · rw [← hN]; exact st.tick0 x e1 d h1 h2 h3
        · rw [← hN]; exact st.tick1 x e1 d h1 h2 h3
      · refine ⟨?_, fun h h1 h2 h3 => keep _ (t0 (by omega) h1 h2 h3),
          fun h h1 h2 h3 => keep _ (t1 (by omega) h1 h2 h3)⟩
        rw [e2]
        by_cases c' : q < n
        · simp [c, c', Nat.lt_succ_of_lt c']
        · simp [c, c', show ¬ q < n + 1 by omega]
    · intro q y e d
      obtain ⟨x, hx, hd⟩ := st.back q y e d
      exact k1 q x hx hd

/-- What `finish` has done with the run of an animation: its task, its step, and the abort when its element
    has been destroyed. -/
def endX (now : F) (gone : List Nat) (x : Run F) : Run F :=
  let y := advX now (beginX x)
  if gone.contains x.el then { y with aborted := true, styled := false } else y

theorem beginX_el (x : Run F) : (beginX x).el = x.el := by simp only [beginX]; split <;> rfl

theorem advX_el (now : F) (x : Run F) : (advX now x).el = x.el := by
  simp only [advX, finX]
  split
  · rfl
  · split <;> (try split) <;> (try split) <;> rfl

theorem inv_sweep {S : St F} (i : Inv P S) : Inv P (sweep S) := by
  simp only [sweep]
  generalize ((S.items.filter (goneNow S)).map (·.el)) = gone
  have back : ∀ (q : Nat) (y : Run F), (S.runs.map (fun x => if gone.contains x.el then
      { x with aborted := true, styled := false } else x))[q]? = some y →
      ∃ x : Run F, S.runs[q]? = some x ∧ Later x y ∧ (x.dir = none → RunOK S.now y) := by
    intro q y e
    rw [List.getElem?_map] at e
    cases hx : S.runs[q]? with
    | none => rw [hx] at e; cases e
    | some x =>
      rw [hx] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      refine ⟨x, rfl, ?_, fun d => ?_⟩
      · split
        · exact later_abort x
        · exact Later.refl x
      · split
        · exact (i.run q x hx d).abort
        · exact i.run q x hx d
  have g : Grow S.runs (S.runs.map (fun x => if gone.contains x.el then
      { x with aborted := true, styled := false } else x)) := by
    intro q x e
    refine ⟨_, by rw [List.getElem?_map, e]; rfl, ?_⟩
    dsimp only
    split
    · exact later_abort x
    · exact Later.refl x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y e d
    obtain ⟨x, _, l, ok⟩ := back q y e
    exact ok (l.dir ▸ d)
  · intro q y p e hc
    obtain ⟨x, hx, l, _⟩ := back q y e
    obtain ⟨z, hz, hd⟩ := i.cpT q x p hx (l.cp ▸ hc)
    obtain ⟨w, hw, m⟩ := g p z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro el d b q e
    obtain ⟨z, hz, hd⟩ := i.latT el d b q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, by rw [m.dir]; exact hd⟩
  · intro q y e hd ha
    obtain ⟨x, hx, l, _⟩ := back q y e
    have : x.aborted = false := by
      cases hq : x.aborted with
      | false => rfl
      | true => rw [l.ab hq] at ha; cases ha
    rw [l.el]
    exact i.recd q x hx (l.dir ▸ hd) this
  · intro el q e
    obtain ⟨z, hz, hd, he⟩ := i.recT el q e
    obtain ⟨w, hw, m⟩ := g q z hz
    exact ⟨w, hw, m.dir.trans hd, m.el.trans he⟩
  · intro T e he
    exact (i.log T e he).grow g

/-- What the end of a flush or the first part of an animation frame does. -/
structure Finished (P : Prog F) (S S' : St F) (gone : List Nat) : Prop where
  inv : Inv P S'
  now : S'.now = S.now
  env : S'.env = S.env
  order : S'.order = S.order
  next : S'.next = S.next
  inline : S'.inline = S.inline
  saved : S'.saved = S.saved
  user : S'.user = S.user
  log : ∃ L, S'.log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false
  items : ∃ p : Item → Bool,
    S'.items = S.items.filter (fun i => !p i) ∧ gone = (S.items.filter p).map (·.el) ∧
      ∀ i, p i = true → i.out ≠ none
  runs : ∀ (q : Nat) (x : Run F), S.runs[q]? = some x → x.dir = none →
    S'.runs[q]? = some (endX S.now gone x)
  tick0 : ∀ (q : Nat) (x : Run F), S.runs[q]? = some x → x.dir = none → x.cfg.tick = true →
    x.begun = false → x.aborted = false → (S.now, .tick q x.el 0) ∈ S'.log
  tick1 : ∀ (q : Nat) (x : Run F), S.runs[q]? = some x → x.dir = none → x.cfg.tick = true → x.done = false →
    (advX S.now (beginX x)).done = true → (S.now, .tick q x.el 1) ∈ S'.log
  back : ∀ (q : Nat) (y : Run F), S'.runs[q]? = some y → y.dir = none →
    ∃ x : Run F, S.runs[q]? = some x ∧ x.dir = none

theorem finish_spec {S : St F} (i : Inv P S) : ∃ gone, Finished P S (finish S) gone := by
  simp only [finish]
  obtain ⟨i1, b1, r1, k1⟩ := fold_steps beginRun beginX S.now (fun S r i _ => step_beginRun i r)
    S.runs.length S i rfl
  generalize (List.range S.runs.length).foldl beginRun S = S1 at i1 b1 r1 k1 ⊢
  obtain ⟨i2, b2, r2, k2⟩ := fold_steps advance (advX S.now) S.now
    (fun S' r i h => h ▸ step_advance i r) S1.runs.length S1 i1 b1.now
  generalize (List.range S1.runs.length).foldl advance S1 = S2 at i2 b2 r2 k2 ⊢
  have b := b1.trans b2
  refine ⟨(S2.items.filter (goneNow S2)).map (·.el), inv_sweep i2, b.now, b.env, b.order, b.next, b.inline,
    b.saved, b.user, b.log, ⟨goneNow S2, by rw [← b.items]; rfl, by rw [b.items], ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj hn
    simp only [goneNow, hn] at hj; cases hj
  · intro q x e d
    have e1 := (r1 q x e d).1
    simp only [(List.getElem?_eq_some_iff.1 e).1, ite_true] at e1
    obtain ⟨y, hy, l⟩ := b1.grow q x e
    rw [e1] at hy; cases hy
    have e2 := (r2 q _ e1 (l.dir.trans d)).1
    simp only [(List.getElem?_eq_some_iff.1 e1).1, ite_true] at e2
    simp only [sweep, List.getElem?_map, e2, Option.map_some, endX, advX_el, beginX_el]
  · intro q x e d ht hb ha
    have h := (r1 q x e d).2.1 (List.getElem?_eq_some_iff.1 e).1 ht hb (by simp [beginX, hb, ha])
    obtain ⟨L, hL, _⟩ := b2.log
    change _ ∈ S2.log
    rw [hL]; exact List.mem_append_left _ h
  · intro q x e d ht hn hf
    have e1 := (r1 q x e d).1
    simp only [(List.getElem?_eq_some_iff.1 e).1, ite_true] at e1
    obtain ⟨y, hy, l⟩ := b1.grow q x e
    rw [e1] at hy; cases hy
    have h := (r2 q _ e1 (l.dir.trans d)).2.2 (List.getElem?_eq_some_iff.1 e1).1 (by rw [l.cfg]; exact ht)
      (by simp only [beginX]; split <;> exact hn) hf
    rw [l.el] at h; exact h
  · intro q y e d
    simp only [sweep, List.getElem?_map] at e
    cases hq : S2.runs[q]? with
    | none => rw [hq] at e; cases e
    | some z =>
      rw [hq] at e
      simp only [Option.map_some, Option.some.injEq] at e
      have dz : z.dir = none := by split at e <;> rw [← e] at d <;> exact d
      obtain ⟨w, hw, dw⟩ := k2 q z hq dz
      exact k1 q w hw dw

/-! ## Between the operations -/

/-- A run of an animation between two operations: its task has run, and it is not due. -/
structure Tight (now : F) (x : Run F) : Prop where
  begun : x.aborted = false → x.begun = true
  wait : ∀ due, x.aborted = false → x.phase = .wait due → now < due
  play : ∀ tm, x.aborted = false → x.phase = .play tm → now < tm.endsAt
  fin : ∀ tm a, x.phase = .fin tm a → x.aborted = true

theorem beginX_begun (x : Run F) (h : (beginX x).aborted = false) : (beginX x).begun = true := by
  revert h
  simp only [beginX]
  cases h1 : x.begun <;> cases h2 : x.aborted <;> simp [h1, h2]

theorem tight_endX {now : F} {gone : List Nat} {x : Run F} (h : RunOK now x) : Tight now (endX now gone x) := by
  have hb : (beginX x).phase = x.phase ∧ (beginX x).cfg = x.cfg ∧ (beginX x).aborted = x.aborted := by
    simp only [beginX]; split <;> exact ⟨rfl, rfl, rfl⟩
  have hb' := beginX_begun x
  have key : Tight now (advX now (beginX x)) := by
    generalize beginX x = y at hb hb' ⊢
    simp only [advX]
    cases ha : y.aborted with
    | true =>
      simp only [ite_true]
      exact ⟨fun e => by (rw [ha] at e; cases e), fun _ e => by (rw [ha] at e; cases e),
        fun _ e => by (rw [ha] at e; cases e), fun _ _ _ => ha⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hp : y.phase with
      | wait due =>
        simp only
        split
        · rename_i c
          exact ⟨hb', fun d _ e => by (rw [hp] at e; cases e; exact c), fun _ _ e => by (rw [hp] at e; cases e),
            fun _ _ e => by (rw [hp] at e; cases e)⟩
        · split
          · exact ⟨fun e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ => rfl⟩
          · rename_i d0
            refine ⟨fun _ => hb' ha, (fun d _ e => by cases e), ?_, (fun _ _ e => by cases e)⟩
            intro tm _ e; cases e
            rw [endsAt_eq]
            have := h.dur; rw [← hb.2.1] at this
            grind
      | play tm =>
        simp only
        split
        · rename_i c
          exact ⟨hb', fun d _ e => by (rw [hp] at e; cases e), fun _ _ e => by (rw [hp] at e; cases e; exact c),
            fun _ _ e => by (rw [hp] at e; cases e)⟩
        · exact ⟨fun e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ => rfl⟩
      | fin tm a =>
        exact absurd (h.fin tm a (hb.1 ▸ hp)).1 (by rw [← hb.2.2, ha]; simp)
  simp only [endX]
  split
  · exact ⟨fun e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ => rfl⟩
  · exact key

end Pkg13Transitions10
end SvelteRender
