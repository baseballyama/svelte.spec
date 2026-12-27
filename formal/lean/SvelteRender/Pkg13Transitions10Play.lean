/-
  Annex D.6 (SvelteRender), package 13-transitions-10: more on how animations are played (animate.play) and
  aborted (animate.abort): the progress with which the styles of `css` apply, animations without a duration,
  and that nothing happens to a run after it has been aborted (sec-abortrun).
-/
import SvelteRender.Pkg13Transitions10Reqs

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {P : Prog F} {H : Host F}

/-! ## The styles -/

/-- **animate.play**, the styles: between the operations, the document has exactly one Web Animation for a
    run of an animation that is not over, and none for one that is. It has the styles of the `css` function,
    if there is one, for the progress 0 until the delay has elapsed, and then for `easing` of the elapsed part
    of the duration. -/
theorem animate_styles (hP : P.Timed) {S : St F} (h : Reach P H S) (r : Nat) (x : Run F)
    (hx : S.runs[r]? = some x) (hd : x.dir = none) :
    (x.aborted = true → effectOf S.now x = none) ∧
    (x.aborted = false → ∃ t, effectOf S.now x = some ⟨x.el, none, x.cfg.css, t⟩ ∧
      ⟨x.el, none, x.cfg.css, t⟩ ∈ (dom S).effects ∧
      ((S.now < x.req + x.cfg.delay ∧ t = 0) ∨
       ∃ s, x.phase = .play (startTiming x.cfg 1 0 s) ∧ x.req + x.cfg.delay ≤ s ∧ s ≤ S.now ∧
         S.now < s + x.cfg.duration ∧ t = x.cfg.easing ((S.now - s) / x.cfg.duration))) := by
  have hb := ((reach_good hP h).tight r x hx hd).begun
  obtain ⟨hi, _, h1, h2, _⟩ := animate_play hP h r x hx hd
  refine ⟨fun a => (h2 a).2, fun a => ?_⟩
  obtain ⟨_, h3⟩ := h1 a
  have mem : ∀ e, effectOf S.now x = some e → e ∈ (dom S).effects := fun e he =>
    List.mem_filterMap.2 ⟨x, List.mem_of_getElem? hx, he⟩
  rcases h3 with ⟨hp, hw⟩ | ⟨s, hp, h4, h5, h6⟩
  · have e : effectOf S.now x = some ⟨x.el, none, x.cfg.css, 0⟩ := by
      simp only [effectOf, hb a, a, Run.done, hp, hd, Run.progress, Run.target, hi, Bool.not_false,
        Bool.true_and, Bool.true_or, ite_true]
      have : (1 : F) - 1 = 0 := by grind
      rw [this]
    exact ⟨0, e, mem _ e, .inl ⟨hw, rfl⟩⟩
  · have e : effectOf S.now x = some ⟨x.el, none, x.cfg.css, x.cfg.easing ((S.now - s) / x.cfg.duration)⟩ := by
      simp only [effectOf, hb a, a, Run.done, hp, hd, Run.progress, Bool.not_false,
        Bool.true_and, Bool.true_or, ite_true, animate_progress, h6]
    exact ⟨_, e, mem _ e, .inr ⟨s, hp, h4, h5, h6, rfl⟩⟩

/-! ## Animations without a duration -/

/-- **animate.play**, an animation with a delay and the duration 0: at the first animation frame at which the
    delay has elapsed, `tick` is called with 1, and the run is over and has no styles. -/
theorem animate_play_delay_only (hP : P.Timed) {S : St F} (h : Reach P H S) {T : F} (hT : S.now ≤ T) (r : Nat)
    (x : Run F) (hx : S.runs[r]? = some x) (hd : x.dir = none) (ha : x.aborted = false)
    (stay : ∃ i ∈ (frame S T).items, i.el = x.el) {due : F} (hp : x.phase = .wait due)
    (h1 : x.req + x.cfg.delay ≤ T) (h0 : x.cfg.duration = 0) :
    (frame S T).runs[r]? =
        some { x with phase := .fin (startTiming x.cfg 1 0 T) T, aborted := true, styled := false } ∧
      (x.cfg.tick = true → (T, .tick r x.el 1) ∈ (frame S T).log) := by
  have g := reach_good hP h
  obtain ⟨_, gone, f, b, e⟩ := frame_spec g hT
  have hb := (g.tight r x hx hd).begun ha
  have hw := (g.inv.run r x hx hd).wait due hp
  have ng : gone.contains x.el = false := by
    have := not_gone f (⟨g.items.els, g.items.keys, g.items.lt, g.items.on⟩ : Items { S with now := T })
      (e := x.el) (by rw [← b.items]; exact stay)
    simpa using this
  have h2 : ¬ T < x.req + x.cfg.delay := by grind
  have e1 : advX T x = finX (startTiming x.cfg 1 0 T) T x := by
    simp only [advX, ha, hp, Bool.false_eq_true, ite_false, hw, h2, h0, ite_true]
  refine ⟨?_, fun ht => ?_⟩
  · rw [e, f.runs r x hx hd]
    simp only [endX, ng, beginX, hb, Bool.true_or, ite_true, Bool.false_eq_true, ite_false, e1, finX]
  · obtain ⟨L, hL, _⟩ := b.log
    rw [hL]
    refine List.mem_append_left _ (f.tick1 r x hx hd ht (by simp only [Run.done, hp]) ?_)
    simp only [beginX, hb, Bool.true_or, ite_true]
    rw [e1]; rfl

theorem applyAnim_log (hP : P.Timed) (S : St F) (m : Nat × Nat × Rect F) :
    ∃ L, (applyAnim P H S m).log = S.log ++ L := by
  have hl := (dropAnim_rest S m.1).2.1
  cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
  | true => exact ⟨[], by rw [applyAnim_same S m hs, hl, List.append_nil]⟩
  | false =>
    obtain ⟨x, L, e, _⟩ := applyAnim_launch hP S m hs
    exact ⟨_, by rw [e]; simp only [launch, hl]; rfl⟩

theorem fold_log (hP : P.Timed) : ∀ (mv : List (Nat × Nat × Rect F)) (S : St F),
    ∃ L, (mv.foldl (applyAnim P H) S).log = S.log ++ L
  | [], S => ⟨[], by simp⟩
  | m :: ms, S => by
    obtain ⟨L, hL⟩ := applyAnim_log (H := H) hP S m
    obtain ⟨M, hM⟩ := fold_log hP ms (applyAnim P H S m)
    exact ⟨L ++ M, by rw [List.foldl_cons, hM, hL, List.append_assoc]⟩

/-- A new call that returned a configuration without a duration and a delay has a finished run. -/
theorem fold_zero (hP : P.Timed) : ∀ (mv : List (Nat × Nat × Rect F)) {S : St F}, Inv P S →
    (mv.map (·.1)).Nodup → ∀ (T : F) (r el f : Nat) (p : Option Nat) (a b : Rect F),
    (P.anim f a b p).immediate = true →
    (T, .anim r el f p a b) ∈ (mv.foldl (applyAnim P H) S).log → (T, .anim r el f p a b) ∈ S.log ∨
      ∃ x : Run F, (mv.foldl (applyAnim P H) S).runs[r]? = some x ∧ x.dir = none ∧
        x.phase = .fin (startTiming (P.anim f a b p) 1 0 T) T ∧ x.aborted = true ∧
        ((P.anim f a b p).tick = true → (T, .tick r el 1) ∈ (mv.foldl (applyAnim P H) S).log)
  | [], _, _, _, _, _, _, _, _, _, _, _, h => .inl h
  | m :: ms, S, i, nd, T, r, el, f, p, a, b, him, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.foldl_cons] at h ⊢
    rcases fold_zero hP ms (inv_applyAnim hP i m) nd.2 T r el f p a b him h with h | h
    · have hl := (dropAnim_rest S m.1).2.1
      cases hs : m.2.2.same (H.rect (dom (dropAnim S m.1)) m.1) with
      | true => rw [applyAnim_same S m hs, hl] at h; exact .inl h
      | false =>
        obtain ⟨x, L, e, h1, h2, h3, h4, h5, _, h7, h8, _, h9⟩ := applyAnim_launch hP S m hs
        have h' := h
        rw [e] at h'
        simp only [launch, hl, List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · exact .inl h'
        · cases h'
          have hx : (applyAnim P H S m).runs[(dropAnim S m.1).runs.length]? = some x := by
            rw [e]; simp [launch]
          obtain ⟨k1, k2, k3⟩ := h9 (by rw [h4]; exact him)
          refine .inr ⟨x, fold_other hP ms (inv_applyAnim hP i m) hx (by rw [h1]; exact nd.1), h2,
            by rw [← h4]; exact k1, k2, fun ht => ?_⟩
          obtain ⟨M, hM⟩ := fold_log (H := H) hP ms (applyAnim P H S m)
          rw [hM]
          refine List.mem_append_left _ ?_
          rw [e]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (k3 (by rw [h4]; exact ht)))
        · obtain ⟨_, t, ht, _⟩ := h7 _ h'
          cases ht
    · exact .inr h

/-- **animate.play**, an animation without a delay and a duration: the flush that calls the animation function
    calls `tick` with 1, and when it returns the run is over and has no styles. -/
theorem animate_play_zero (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (T : F) (r el f : Nat) (p : Option Nat) (a b : Rect F)
    (h1 : (T, .anim r el f p a b) ∈ (flush P H S ks env late).log) (h2 : (T, .anim r el f p a b) ∉ S.log)
    (h3 : (P.anim f a b p).delay = 0) (h4 : (P.anim f a b p).duration = 0) :
    (∃ x : Run F, (flush P H S ks env late).runs[r]? = some x ∧ x.done = true ∧ x.aborted = true ∧
      x.styled = false) ∧
    ((P.anim f a b p).tick = true → (T, .tick r el 1) ∈ (flush P H S ks env late).log) := by
  have g := reach_good hP h
  have him : (P.anim f a b p).immediate = true := by simp [Config.immediate, h3, h4]
  have u := startState_spec (H := H) g.inv g.items ks env late
  obtain ⟨i1, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
    ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items nd) (by simp)
  have fz := fold_zero (H := H) hP (moving H S ks) u.inv (moving_nodup g.items nd) T r el f p a b him
  have iF := (flush_spec (H := H) hP g.inv g.items nd env late).inv
  change Inv P (finish ((moving H S ks).foldl (applyAnim P H) (startState P H S ks env late))) at iF
  change (_, _) ∈ (finish ((moving H S ks).foldl (applyAnim P H) (startState P H S ks env late))).log at h1
  change (∃ x : Run F, (finish ((moving H S ks).foldl (applyAnim P H)
      (startState P H S ks env late))).runs[r]? = some x ∧ _) ∧ (_ → (_, _) ∈
      (finish ((moving H S ks).foldl (applyAnim P H) (startState P H S ks env late))).log)
  obtain ⟨gone, q⟩ := finish_spec i1
  obtain ⟨L, hL, nL⟩ := q.log
  obtain ⟨M, hM, nM⟩ := u.log
  rw [hL] at h1 ⊢
  have h5 := (List.mem_append.1 h1).resolve_right (fun c => absurd (nL _ c) (by simp [Log.isAnim]))
  rcases fz h5 with h6 | ⟨x, hx, hd, hp, ha, ht⟩
  · rw [hM] at h6
    rcases List.mem_append.1 h6 with h6 | h6
    · exact absurd h6 h2
    · exact absurd (nM _ h6) (by simp [Log.isAnim])
  · refine ⟨?_, fun t => List.mem_append_left _ (ht t)⟩
    have hr := q.runs r x hx hd
    have e : ∃ y : Run F, endX ((moving H S ks).foldl (applyAnim P H)
        (startState P H S ks env late)).now gone x = y ∧ y.phase = x.phase ∧ y.aborted = true ∧ y.dir = none := by
      refine ⟨_, rfl, ?_⟩
      simp only [endX, beginX, advX, ha, Bool.or_true, ite_true]
      split
      · exact ⟨rfl, rfl, hd⟩
      · exact ⟨rfl, ha, hd⟩
    obtain ⟨y, e1, e2, e3, e4⟩ := e
    rw [e1] at hr
    exact ⟨y, hr, by simp only [Run.done, e2, hp], e3, (iF.run r y hr e4).ab e3⟩

/-! ## Nothing happens to an aborted run (sec-abortrun) -/

/-- The run `r` exists and is aborted. -/
def Dead (r : Nat) (S : St F) : Prop := ∃ x : Run F, S.runs[r]? = some x ∧ x.aborted = true

/-- When the run `r` is aborted, it stays so, and there is no new call of its `tick` function. -/
def Quiet (r : Nat) (S S' : St F) : Prop :=
  Dead r S → Dead r S' ∧ ∀ T el t, (T, .tick r el t) ∈ S'.log → (T, .tick r el t) ∈ S.log

theorem Quiet.refl (r : Nat) (S : St F) : Quiet r S S := fun d => ⟨d, fun _ _ _ h => h⟩

theorem Quiet.trans {r : Nat} {S S' S'' : St F} (h : Quiet r S S') (k : Quiet r S' S'') : Quiet r S S'' :=
  fun d => by
    obtain ⟨d1, l1⟩ := h d
    obtain ⟨d2, l2⟩ := k d1
    exact ⟨d2, fun T el t m => l1 T el t (l2 T el t m)⟩

/-- An operation that changes neither the runs nor the log. -/
theorem quiet_of {r : Nat} {S S' : St F} (h1 : S'.runs = S.runs) (h2 : S'.log = S.log) : Quiet r S S' :=
  fun ⟨x, hx, ha⟩ => ⟨⟨x, by rw [h1]; exact hx, ha⟩, fun _ _ _ h => by rw [← h2]; exact h⟩

theorem quiet_foldl {α : Type} {r : Nat} (f : St F → α → St F) (h : ∀ S a, Quiet r S (f S a)) :
    ∀ (l : List α) (S : St F), Quiet r S (l.foldl f S)
  | [], S => Quiet.refl r S
  | a :: l, S => (h S a).trans (quiet_foldl f h l _)

theorem quiet_setRun {r : Nat} (S : St F) (q : Nat) (f : Run F → Run F)
    (h : ∀ x, x.aborted = true → (f x).aborted = true) : Quiet r S (S.setRun q f) := by
  rintro ⟨x, hx, ha⟩
  refine ⟨⟨if q = r then f x else x, by rw [getElem?_setRun, hx]; rfl, ?_⟩, fun _ _ _ h => h⟩
  split
  · exact h x ha
  · exact ha

theorem quiet_add {r : Nat} (S : St F) (e : Log F) (h : ∀ el t, e ≠ .tick r el t) : Quiet r S (S.add e) := by
  rintro ⟨x, hx, ha⟩
  refine ⟨⟨x, hx, ha⟩, fun T el t m => ?_⟩
  rcases List.mem_append.1 m with m | m
  · exact m
  · simp only [List.mem_singleton, Prod.mk.injEq] at m
    exact absurd m.2.symm (h el t)

theorem quiet_abortRun {r : Nat} (S : St F) (q : Nat) : Quiet r S (abortRun S q) :=
  quiet_setRun S q _ (fun _ _ => rfl)

theorem quiet_abortOpt {r : Nat} (S : St F) (o : Option Nat) : Quiet r S (abortOpt S o) := by
  cases o with
  | none => exact Quiet.refl r S
  | some q => exact quiet_abortRun S q

theorem quiet_finishRun {r : Nat} (S : St F) {q : Nat} (n : q ≠ r) : Quiet r S (finishRun S q) := by
  simp only [finishRun]
  cases S.runs[q]? with
  | none => exact Quiet.refl r S
  | some x =>
    simp only
    cases x.phase with
    | wait due => exact Quiet.refl r S
    | fin tm a => exact Quiet.refl r S
    | play tm =>
      simp only
      have h1 : Quiet r S (S.setRun q (fun y => { y with phase := .fin tm S.now })) :=
        quiet_setRun S q _ (fun _ h => h)
      generalize S.setRun q (fun y => { y with phase := .fin tm S.now }) = S1 at h1 ⊢
      have h2 : Quiet r S (if x.cfg.tick then S1.add (.tick q x.el x.target) else S1) := by
        split
        · refine h1.trans (quiet_add S1 _ (fun el t e => ?_))
          cases e; exact n rfl
        · exact h1
      generalize (if x.cfg.tick then S1.add (.tick q x.el x.target) else S1) = S2 at h2 ⊢
      split
      · exact h2
      · cases x.dir with
        | none => exact h2.trans ((quiet_abortRun S2 q).trans (quiet_of rfl rfl))
        | some d =>
          simp only
          have h3 : ∀ n, Quiet r S (S2.add (.event q x.el n)) := fun n =>
            h2.trans (quiet_add S2 _ (fun _ _ e => by cases e))
          split
          · exact Quiet.trans ((h3 _).trans (quiet_abortRun _ q)) (quiet_of rfl rfl)
          · exact h3 _

theorem quiet_startRun {r : Nat} (S : St F) {q : Nat} (n : q ≠ r) : Quiet r S (startRun S q) := by
  simp only [startRun]
  cases S.runs[q]? with
  | none => exact Quiet.refl r S
  | some x =>
    simp only
    have h1 : Quiet r S (if x.dir.isSome then
        S.add (.event q x.el (if x.intro then "introstart" else "outrostart")) else S) := by
      split
      · exact quiet_add S _ (fun _ _ e => by cases e)
      · exact Quiet.refl r S
    generalize (if x.dir.isSome then
        S.add (.event q x.el (if x.intro then "introstart" else "outrostart")) else S) = S1 at h1 ⊢
    have h2 := h1.trans (quiet_abortOpt S1 x.cp)
    split
    · refine Quiet.trans ?_ (quiet_finishRun _ n)
      exact h2.trans (quiet_setRun _ q _ (fun _ h => h))
    · exact h2.trans (quiet_setRun _ q _ (fun _ h => h))

theorem quiet_beginRun {r : Nat} (S : St F) (q : Nat) : Quiet r S (beginRun S q) := by
  intro d
  obtain ⟨y, hy, ha⟩ := id d
  simp only [beginRun]
  cases hx : S.runs[q]? with
  | none => exact Quiet.refl r S d
  | some x =>
    simp only
    split
    · exact Quiet.refl r S d
    · rename_i c
      have n : q ≠ r := by
        intro e; subst e; rw [hx] at hy; cases hy; simp [ha] at c
      have h1 : Quiet r S (S.setRun q (fun y => { y with
          begun := true, styled := (x.intro && x.cp.isNone) && y.cfg.css })) := quiet_setRun S q _ (fun _ h => h)
      split
      · exact h1.trans (quiet_add _ _ (fun el t e => by cases e; exact n rfl)) d
      · exact h1 d

theorem quiet_advance {r : Nat} (S : St F) (q : Nat) : Quiet r S (advance S q) := by
  intro d
  obtain ⟨y, hy, ha⟩ := id d
  simp only [advance]
  cases hx : S.runs[q]? with
  | none => exact Quiet.refl r S d
  | some x =>
    simp only
    split
    · exact Quiet.refl r S d
    · rename_i c
      have n : q ≠ r := by
        intro e; subst e; rw [hx] at hy; cases hy; exact c ha
      cases x.phase with
      | wait due =>
        simp only
        split
        · exact Quiet.refl r S d
        · exact quiet_startRun S n d
      | play tm =>
        simp only
        split
        · exact Quiet.refl r S d
        · exact quiet_finishRun S n d
      | fin tm a => exact Quiet.refl r S d

theorem quiet_tickRun {r : Nat} (S : St F) (q : Nat) : Quiet r S (tickRun S q) := by
  intro d
  obtain ⟨y, hy, ha⟩ := id d
  simp only [tickRun]
  cases hx : S.runs[q]? with
  | none => exact Quiet.refl r S d
  | some x =>
    simp only
    cases x.phase with
    | wait due => exact Quiet.refl r S d
    | fin tm a => exact Quiet.refl r S d
    | play tm =>
      simp only
      split
      · rename_i c
        have n : q ≠ r := by
          intro e; subst e; rw [hx] at hy; cases hy; simp [ha] at c
        exact quiet_add _ _ (fun el t e => by cases e; exact n rfl) d
      · exact Quiet.refl r S d

theorem quiet_push {r : Nat} (S : St F) (x : Run F) : Quiet r S { S with runs := S.runs ++ [x] } := by
  rintro ⟨y, hy, ha⟩
  exact ⟨⟨y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1).trans hy, ha⟩, fun _ _ _ h => h⟩

theorem quiet_request {r : Nat} (S : St F) (el : Nat) (dir : Option Nat) (c : Config F) (b : Bool)
    (cp : Option Nat) : Quiet r S (request S el dir c b cp).1 := by
  intro d
  obtain ⟨y, hy, ha⟩ := id d
  have n : S.runs.length ≠ r := by
    have := (List.getElem?_eq_some_iff.1 hy).1; omega
  have h1 : Quiet r S (deactivate S cp) := by
    cases cp with
    | none => exact Quiet.refl r S
    | some q => exact quiet_setRun S q _ (fun _ h => h)
  simp only [request]
  split
  · exact h1.trans ((quiet_push _ _).trans (quiet_startRun _ n)) d
  · exact h1.trans (quiet_push _ _) d

theorem quiet_transitionIn {r : Nat} (S : St F) (el : Nat) (d : Nat × Dir F) :
    Quiet r S (transitionIn S el d) := by
  simp only [transitionIn]
  split
  · exact quiet_abortOpt S _
  · have h1 : Quiet r S (if !d.2.isOut then abortOpt S (S.latest el d.1 true) else S) := by
      split
      · exact quiet_abortOpt S _
      · exact Quiet.refl r S
    exact h1.trans ((quiet_request _ _ _ _ _ _).trans (quiet_of rfl rfl))

theorem quiet_transitionOut {r : Nat} (S : St F) (el : Nat) (d : Nat × Dir F) :
    Quiet r S (transitionOut S el d).1 := by
  simp only [transitionOut]
  split
  · exact Quiet.refl r S
  · exact (quiet_request _ _ _ _ _ _).trans (quiet_of rfl rfl)

theorem quiet_intros {r : Nat} (S : St F) (el : Nat) : Quiet r S (intros P S el) :=
  quiet_foldl _ (fun S d => quiet_transitionIn S el d) _ S

theorem quiet_outros {r : Nat} (S : St F) (el : Nat) : Quiet r S (outros P S el).1 := by
  have : ∀ (l : List (Nat × Dir F)) (acc : St F × List Nat), Quiet r acc.1 (l.foldl (fun acc d =>
        let (S, r) := transitionOut acc.1 el d
        (S, acc.2 ++ r)) acc).1 := by
    intro l
    induction l with
    | nil => intro acc; exact Quiet.refl r _
    | cons d l ih => 
      intro acc
      rw [List.foldl_cons]
      exact Quiet.trans (S' := (transitionOut acc.1 el d).1) (quiet_transitionOut acc.1 el d)
        (ih ((transitionOut acc.1 el d).1, acc.2 ++ (transitionOut acc.1 el d).2))
  exact this _ (S, [])

theorem quiet_pauseAll {r : Nat} (S : St F) (rem : List Item) : Quiet r S (pauseAll P S rem) := by
  have : ∀ (l : List Item) (acc : St F × List (Nat × List Nat)), Quiet r acc.1 (l.foldl (fun acc i =>
      let (S, w) := outros P acc.1 i.el
      (S, acc.2 ++ [(i.el, w)])) acc).1 := by
    intro l
    induction l with
    | nil => intro acc; exact Quiet.refl r _
    | cons a l ih => 
      intro acc
      rw [List.foldl_cons]
      exact Quiet.trans (S' := (outros P acc.1 a.el).1) (quiet_outros acc.1 a.el)
        (ih ((outros P acc.1 a.el).1, acc.2 ++ [(a.el, (outros P acc.1 a.el).2)]))
  simp only [pauseAll]
  exact (this rem (S, [])).trans (quiet_of rfl rfl)

theorem quiet_place {r : Nat} (S : St F) (ks : List Nat) : Quiet r S (place P S ks) := quiet_of rfl rfl

theorem quiet_fix {r : Nat} (S : St F) (els : List Nat) : Quiet r S (fix H S els) := quiet_of rfl rfl

theorem quiet_unfix {r : Nat} (S : St F) (el : Nat) : Quiet r S (unfix S el) :=
  fun d => ⟨d, fun _ _ _ h => h⟩

theorem quiet_resumeAll {r : Nat} (S : St F) (ks : List Nat) : Quiet r S (resumeAll P S ks) := by
  have : ∀ (l : List Item) (S : St F),
      Quiet r S (l.foldl (fun S i => intros P (unfix S i.el) i.el) S) := by
    intro l
    induction l with
    | nil => intro S; exact Quiet.refl r S
    | cons a l ih =>
      intro S
      rw [List.foldl_cons]
      exact ((quiet_unfix S a.el).trans (quiet_intros (P := P) (unfix S a.el) a.el)).trans (ih _)
  exact this _ S

theorem quiet_env {r : Nat} (S : St F) (env : Env) : Quiet r S { S with env := env } :=
  fun d => ⟨d, fun _ _ _ h => h⟩

theorem quiet_startState {r : Nat} (S : St F) (ks : List Nat) (env late : Env) :
    Quiet r S (startState P H S ks env late) := by
  have h1 : Quiet r S (placed P { S with env := env } ks) :=
    ((quiet_env S env).trans (quiet_resumeAll (P := P) _ ks)).trans (quiet_place (P := P) _ ks)
  have h2 : ∀ (S₁ : St F) (els : List Nat) (rem : List Item) (l : List Nat), Quiet r S S₁ →
      Quiet r S { l.foldl (intros P) (pauseAll P (fix H S₁ els) rem) with env := late } := by
    intro S₁ els rem l h
    have h3 := (h.trans (quiet_fix (H := H) S₁ els)).trans (quiet_pauseAll (P := P) _ rem)
    exact (h3.trans (quiet_foldl (intros P) (fun S el => quiet_intros S el) l _)).trans (quiet_env _ late)
  exact h2 _ _ _ _ h1

theorem quiet_applyAnim {r : Nat} (S : St F) (m : Nat × Nat × Rect F) : Quiet r S (applyAnim P H S m) := by
  have h1 : Quiet r S ((abortOpt S (S.anims m.1)).setAnim m.1 none) :=
    (quiet_abortOpt S _).trans (quiet_of rfl rfl)
  simp only [applyAnim]
  split
  · exact h1
  · exact h1.trans ((quiet_add _ _ (fun _ _ e => by cases e)).trans
      ((quiet_request _ _ _ _ _ _).trans (quiet_of rfl rfl)))

theorem quiet_finish {r : Nat} (S : St F) : Quiet r S (finish S) := by
  simp only [finish]
  have h1 : Quiet r S ((List.range S.runs.length).foldl beginRun S) :=
    quiet_foldl _ (fun S q => quiet_beginRun S q) _ S
  generalize (List.range S.runs.length).foldl beginRun S = S1 at h1 ⊢
  have h2 := h1.trans (quiet_foldl advance (fun S q => quiet_advance S q) (List.range S1.runs.length) S1)
  generalize (List.range S1.runs.length).foldl advance S1 = S2 at h2 ⊢
  refine h2.trans ?_
  rintro ⟨x, hx, ha⟩
  refine ⟨?_, fun _ _ _ h => h⟩
  simp only [Dead, sweep, List.getElem?_map, hx, Option.map_some, Option.some.injEq]
  refine ⟨_, rfl, ?_⟩
  split
  · rfl
  · exact ha

/-- **animate.abort**, what it means that a run has been aborted (sec-abortrun): from then on, whatever
    happens, the run stays aborted, its styles do not apply, and its `tick` function is not called. With
    `animate_abort`, the previous animation of an item that an update could animate has no effect from the
    measurement of the new rectangle on. -/
theorem animate_aborted (hP : P.Timed) {S : St F} (h : Reach P H S) (o : Op F) (v : Valid S o) (r : Nat)
    (x : Run F) (hx : S.runs[r]? = some x) (hd : x.dir = none) (ha : x.aborted = true) :
    (∃ y : Run F, (step P H S o).runs[r]? = some y ∧ y.dir = none ∧ y.aborted = true ∧
      effectOf (step P H S o).now y = none) ∧
    ∀ T el t, (T, .tick r el t) ∈ (step P H S o).log → (T, .tick r el t) ∈ S.log := by
  have q : Quiet r S (step P H S o) := by
    cases o with
    | flush ks env late =>
      exact (quiet_startState (H := H) S ks env late).trans
        ((quiet_foldl _ (fun S m => quiet_applyAnim S m) _ _).trans (quiet_finish _))
    | frame T =>
      simp only [step, frame_eq]
      exact (quiet_of rfl rfl : Quiet r S { S with now := T }).trans
        ((quiet_finish _).trans (quiet_foldl _ (fun S q => quiet_tickRun S q) _ _))
    | user k on => simp only [step]; split <;> exact quiet_of rfl rfl
    | style k inl => simp only [step]; split <;> exact quiet_of rfl rfl
  obtain ⟨⟨y, hy, hb⟩, l⟩ := q ⟨x, hx, ha⟩
  refine ⟨⟨y, hy, ?_, hb, by simp [effectOf, hb]⟩, l⟩
  have gr : ∃ z : Run F, (step P H S o).runs[r]? = some z ∧ z.dir = x.dir := by
    have g := reach_good hP h
    cases o with
    | flush ks env late =>
      have u := startState_spec (H := H) g.inv g.items ks env late
      obtain ⟨i1, _, g1, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
        ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items v) (by simp)
      obtain ⟨z, hz, lz⟩ := g1 r x ((u.same.runs r x hd).2 hx)
      obtain ⟨gone, f⟩ := finish_spec i1
      refine ⟨_, f.runs r z hz (lz.dir.trans hd), ?_⟩
      rw [← lz.dir]
      simp only [endX, advX, beginX, finX]
      split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl
    | frame T =>
      obtain ⟨_, gone, f, b, e⟩ := frame_spec g v
      refine ⟨_, by simp only [step]; rw [e]; exact f.runs r x hx hd, ?_⟩
      simp only [endX, advX, beginX, finX]
      split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl
    | user k on => simp only [step]; split <;> exact ⟨x, hx, rfl⟩
    | style k inl => simp only [step]; split <;> exact ⟨x, hx, rfl⟩
  obtain ⟨z, hz, e⟩ := gr
  rw [hy] at hz; cases hz
  exact e.trans hd

end Pkg13Transitions10
end SvelteRender
