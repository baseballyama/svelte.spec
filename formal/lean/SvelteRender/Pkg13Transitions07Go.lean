/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: what a flush and an animation frame leave alone
  (transition.inout.continue, transition.reverse.delay). `Go M u u'` is a step at one clock time in which a run that plays goes on with the
  same timing, unless its end is due, and in which only the managers of `M` get a new intro. `flush_go`: every flush is such
  a step for the managers of units that are being removed and those that the flush creates; `frame_go`: an animation
  frame gives no manager a new intro.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Reqs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU lvI mansI mansI_append mem_mansI tOfL_sub itsL_cons itsU_cons itsU_append)
open SvelteRender.Pkg13Transitions06

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} {M : Nat → Prop}

/-- See the head of the file. -/
structure Go (M : Nat → Prop) (u u' : UState F) : Prop where
  now : u'.now = u.now
  /-- A new intro belongs to a manager of `M`. -/
  nr : ∀ (r : Nat) (x' : URun F) (m : Nat), u'.runs[r]? = some x' → x'.mgr = some m → x'.intro = true →
    M m ∨ ∃ x, u.runs[r]? = some x ∧ x.mgr = some m ∧ x.intro = true
  /-- A run that plays goes on until its end is due. -/
  ph : ∀ (r : Nat) (x : URun F) (tm : Timing F), u.runs[r]? = some x → x.phase = .play tm →
    ∃ x', u'.runs[r]? = some x' ∧ (x'.phase = .play tm ∨ (x'.phase = .fin ∧ tm.endsAt ≤ u.now))
  fi : ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.phase = .fin → ∃ x', u'.runs[r]? = some x' ∧ x'.phase = .fin
  len : u.runs.length ≤ u'.runs.length
  /-- A manager keeps its directive. -/
  dr : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.dir = y.dir

theorem Go.of_dir {u u' : UState F} (h1 : u'.now = u.now) (h2 : u'.runs = u.runs)
    (h3 : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → ∃ y', u'.mgrs[m]? = some y' ∧ y'.dir = y.dir) : Go M u u' :=
  ⟨h1, fun r x m h a b => .inr ⟨x, h2 ▸ h, a, b⟩, fun r x tm h a => ⟨x, h2 ▸ h, .inl a⟩, fun r x h a => ⟨x, h2 ▸ h, a⟩, by rw [h2]; exact Nat.le_refl _, h3⟩

theorem Go.of_eq {u u' : UState F} (h1 : u'.now = u.now) (h2 : u'.runs = u.runs) (h3 : u'.mgrs = u.mgrs) : Go M u u' :=
  .of_dir h1 h2 (fun m y h => ⟨y, by rw [h3]; exact h, rfl⟩)

theorem Go.setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, (f y).dir = y.dir) : Go M u (u.setMgr m f) :=
  .of_dir rfl rfl (fun k y h => by
    rw [mgr_set, h]
    split
    · exact ⟨_, rfl, hf y⟩
    · exact ⟨_, rfl, rfl⟩)

theorem Go.refl (u : UState F) : Go M u u := .of_eq rfl rfl rfl

theorem Go.trans {u1 u2 u3 : UState F} (h1 : Go M u1 u2) (h2 : Go M u2 u3) : Go M u1 u3 := by
  refine ⟨h2.now.trans h1.now, fun r x m h a b => ?_, fun r x tm h a => ?_, fun r x h a => ?_, Nat.le_trans h1.len h2.len, fun m y h => ?_⟩
  · rcases h2.nr r x m h a b with h | ⟨y, c, d, e⟩
    · exact .inl h
    · exact h1.nr r y m c d e
  · obtain ⟨y, b, c | ⟨c, d⟩⟩ := h1.ph r x tm h a
    · obtain ⟨z, e, f⟩ := h2.ph r y tm b c
      exact ⟨z, e, f.imp id (fun f => ⟨f.1, by rw [← h1.now]; exact f.2⟩)⟩
    · obtain ⟨z, e, f⟩ := h2.fi r y b c
      exact ⟨z, e, .inr ⟨f, d⟩⟩
  · obtain ⟨y, b, c⟩ := h1.fi r x h a
    exact h2.fi r y b c
  · obtain ⟨y1, a, b⟩ := h1.dr m y h
    obtain ⟨y2, c, d⟩ := h2.dr m y1 a
    exact ⟨y2, c, d.trans b⟩

/-- A change of one run that keeps its manager and direction. -/
theorem Go.setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, (f x).mgr = x.mgr ∧ (f x).intro = x.intro)
    (hp : ∀ x tm, u.runs[r]? = some x → x.phase = .play tm → (f x).phase = .play tm ∨ ((f x).phase = .fin ∧ tm.endsAt ≤ u.now))
    (hq : ∀ x, u.runs[r]? = some x → x.phase = .fin → (f x).phase = .fin) : Go M u (u.setRun r f) := by
  refine ⟨rfl, fun i x m h a b => ?_, fun i x tm h a => ?_, fun i x h a => ?_, by simp [UState.setRun], fun m y h => ⟨y, h, rfl⟩⟩
  · rw [run_set] at h
    split at h
    · cases hx : u.runs[i]? with
      | none => rw [hx] at h; cases h
      | some y =>
        rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact .inr ⟨y, rfl, (hf y).1 ▸ a, (hf y).2 ▸ b⟩
    · exact .inr ⟨x, h, a, b⟩
  · rw [run_set, h]
    split
    · rename_i e; subst e; exact ⟨_, rfl, hp x tm h a⟩
    · exact ⟨_, rfl, .inl a⟩
  · rw [run_set, h]
    split
    · rename_i e; subst e; exact ⟨_, rfl, hq x h a⟩
    · exact ⟨_, rfl, a⟩

theorem Go.abort (u : UState F) (r : Nat) : Go M u (MotionU.abortRun u r) :=
  .setRun u r _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => .inl h) (fun _ _ h => h)
theorem Go.abortOpt (u : UState F) (o : Option Nat) : Go M u (MotionU.abortOpt u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .abort u r
theorem Go.deact (u : UState F) (o : Option Nat) : Go M u (deactCp u o) := by
  cases o with
  | none => exact .refl u
  | some r => exact .setRun u r _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => .inl h) (fun _ _ h => h)
theorem Go.decr (u : UState F) (p : Nat) : Go M u (MotionU.decr u p) := by
  refine .of_eq ?_ (MotionU.Live.decr_runs u p) (MotionU.Rows091321.decr_mgrs u p)
  unfold MotionU.decr; repeat' split
  all_goals rfl
theorem Go.config (u : UState F) (m : Nat) : Go M u (MotionU.getConfig C.u u m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl _
  · split
    · exact .refl _
    · dsimp only
      split
      · exact .of_eq rfl rfl rfl
      · exact Go.trans (u2 := u.addLog _ _) (.of_eq rfl rfl rfl) (.setMgr _ _ _ (fun _ => rfl))

theorem Go.logs (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F) : Go M u (if b = true then u.addLog k l else u) := by
  cases b
  · exact .refl u
  · exact .of_eq rfl rfl rfl

/-- FinishRun of a run that does not play, or whose end is due. -/
theorem Go.finish (u : UState F) (r : Nat) (h : ∀ x tm, u.runs[r]? = some x → x.phase = .play tm → tm.endsAt ≤ u.now) :
    Go M u (MotionU.finishRun C.u u r) := by
  unfold MotionU.finishRun
  split
  · exact .refl u
  · rename_i x hx
    dsimp only
    have h1 : Go M u (u.setRun r (fun x => { x with phase := .fin })) :=
      .setRun u r _ (fun _ => ⟨rfl, rfl⟩) (fun y tm hy hp => .inr ⟨rfl, h y tm hy hp⟩) (fun _ _ _ => rfl)
    have h2 := h1.trans (.logs (C.u.cfg x.cfg).tick _ x.el (.tick (if x.intro = true then 1 else 0)))
    generalize (if (C.u.cfg x.cfg).tick = true then _ else _ : UState F) = u2 at h2 ⊢
    split
    · exact h2
    · split
      · exact h2.trans (Go.trans (.abort u2 r) (.of_eq rfl rfl rfl))
      · split
        · refine h2.trans (Go.trans (u2 := u2.addLog x.el (.event "introend")) (.of_eq rfl rfl rfl) ?_)
          split
          · exact (Go.abortOpt _ _).trans (.setMgr _ _ _ (fun _ => rfl))
          · exact .setMgr _ _ _ (fun _ => rfl)
        · refine h2.trans (Go.trans (u2 := u2.addLog x.el (.event "outroend")) (.of_eq rfl rfl rfl) ?_)
          split
          · exact .decr _ _
          · exact .refl _

/-- A run that is absent or waits. -/
def Wt (u : UState F) (r : Nat) : Prop := ∀ x, u.runs[r]? = some x → ∃ a, x.phase = .wait a

theorem Wt.set {u : UState F} {r i : Nat} {f : URun F → URun F} (hf : ∀ x, (f x).phase = x.phase) (h : Wt u r) : Wt (u.setRun i f) r := by
  intro x hx
  rw [run_set] at hx
  split at hx
  · cases hy : u.runs[r]? with
    | none => rw [hy] at hx; cases hx
    | some y => rw [hy] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx; rw [hf]; exact h y hy
  · exact h x hx
theorem Wt.abortOpt {u : UState F} {r : Nat} (o : Option Nat) (h : Wt u r) : Wt (MotionU.abortOpt u o) r := by
  cases o with
  | none => exact h
  | some i => exact h.set (fun _ => rfl)
theorem Wt.deact {u : UState F} {r : Nat} (o : Option Nat) (h : Wt u r) : Wt (deactCp u o) r := by
  cases o with
  | none => exact h
  | some i => exact h.set (fun _ => rfl)

/-- StartRun of a run that waits. -/
theorem Go.start (u : UState F) (r : Nat) (h : Wt u r) : Go M u (MotionU.startRun C.u u r) := by
  unfold MotionU.startRun
  split
  · exact .refl u
  · rename_i x hx
    dsimp only
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    have h1 : Go M u ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F) := .of_eq rfl rfl rfl
    have h2 := h1.trans (.logs x.mgr.isSome _ x.el (.event (if x.intro = true then "introstart" else "outrostart")))
    have w2 : Wt (if x.mgr.isSome = true then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) r := by
      split <;> exact h
    generalize (if x.mgr.isSome = true then _ else _ : UState F) = u2 at h2 w2 ⊢
    have h3 := h2.trans (.abortOpt u2 x.cp)
    have w3 := w2.abortOpt x.cp
    generalize MotionU.abortOpt u2 x.cp = u3 at h3 w3 ⊢
    split
    · refine h3.trans (Go.trans (u2 := u3.setRun r (fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro })) (.setRun u3 r _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => .inl h) (fun _ _ h => h)) (.finish _ r ?_))
      intro y tm hy hp
      obtain ⟨a, ha⟩ := w3.set (i := r) (f := fun y => { y with styled := (C.u.cfg x.cfg).css && !y.intro }) (fun _ => rfl) y hy
      rw [hp] at ha; cases ha
    · refine h3.trans (.setRun u3 r _ (fun _ => ⟨rfl, rfl⟩) (fun y tm hy hp => ?_) (fun y hy hp => ?_)) <;>
        (obtain ⟨a, ha⟩ := w3 y hy; rw [hp] at ha; cases ha)

theorem Go.launch (S : St F) (r : Nat) (h : Wt S.u r) : Go M S.u (launch C S r).u := by
  unfold Pkg13Transitions05.launch
  split
  · exact .refl _
  · split
    · unfold startRun
      split
      · exact .refl _
      · exact .start _ _ h
    · exact .refl _

/-- RunTransition for an outro, an animation or a manager of `M`. -/
theorem Go.run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) (hm : i = true → ∀ k, m = some k → M k) :
    Go M S.u (runTransition C S el m c d i cp p).u := by
  have g : Go M S.u ({ S.u with runs := S.u.runs ++ [⟨el, m, i, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, p⟩] } : UState F) := by
    refine ⟨rfl, fun r x k h a b => ?_, fun r x tm h a => ⟨x, ?_, .inl a⟩, fun r x h a => ⟨x, ?_, a⟩, by simp, fun m y h => ⟨y, h, rfl⟩⟩
    · dsimp only at h
      rw [List.getElem?_append] at h
      split at h
      · exact .inr ⟨x, h, a, b⟩
      · have := List.mem_of_getElem? h
        simp only [List.mem_singleton] at this
        subst this
        exact .inl (hm b k a)
    all_goals (dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h)
  have w : Wt ({ S.u with runs := S.u.runs ++ [⟨el, m, i, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, p⟩] } : UState F) S.u.runs.length := by
    intro x hx
    simp at hx
    subst hx; exact ⟨_, rfl⟩
  have h : Go M S.u (pushRun C S el m c d i cp p).u ∧ Wt (pushRun C S el m c d i cp p).u S.u.runs.length := by
    show Go M S.u (ite _ _ _) ∧ Wt (ite _ _ _) _
    split
    · exact ⟨g, w⟩
    · exact ⟨g.trans (.deact _ _), w.deact cp⟩
  unfold runTransition
  dsimp only
  split
  · exact h.1
  · exact h.1.trans (.launch _ _ h.2)

/-! ## The operations -/

/-- A step of the client: `Go`, no manager is lost, and the intros that it schedules are of new managers. -/
structure Gs (M : Nat → Prop) (S S' : St F) : Prop where
  g : Go M S.u S'.u
  ml : S.u.mgrs.length ≤ S'.u.mgrs.length
  ef : ∀ m ∈ S'.effs, m ∈ S.effs ∨ S.u.mgrs.length ≤ m

theorem Gs.refl (S : St F) : Gs M S S := ⟨.refl _, Nat.le_refl _, fun _ h => .inl h⟩
theorem Gs.trans {S1 S2 S3 : St F} (h1 : Gs M S1 S2) (h2 : Gs M S2 S3) : Gs M S1 S3 :=
  ⟨h1.g.trans h2.g, Nat.le_trans h1.ml h2.ml, fun m h => by
    rcases h2.ef m h with h | h
    · exact h1.ef m h
    · exact .inr (Nat.le_trans h1.ml h)⟩

theorem effs_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) : (runTransition C S el m c d i cp p).effs = S.effs := by
  unfold runTransition launch startRun
  dsimp only
  repeat' split
  all_goals rfl

theorem gs_in (S : St F) (m : Nat) (hm : M m) : Gs M S (transitionIn C S m) := by
  refine ⟨?_, Nat.le_of_eq (transitionIn_len S m).symm, fun k h => .inl ?_⟩
  · unfold transitionIn
    split
    · exact .refl _
    split
    · exact .refl _
    rename_i x hx
    have h0 : Go M S.u ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) := .of_eq rfl rfl rfl
    dsimp only
    generalize ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) = u0 at h0 ⊢
    split
    · split
      · unfold resetRun
        split
        · split <;> exact h0.trans (.abort _ _)
        · exact h0.trans (.abort _ _)
      · exact h0
    · have h : ∀ (b : Bool) (u : UState F) (o : Option Nat), Go M u (if b = true then MotionU.abortOpt u o else u) := by
        intro b u o; cases b
        · exact .refl u
        · exact .abortOpt u o
      split
      · exact h0.trans ((h _ _ _).trans ((Go.config (C := C) _ m).trans (.of_eq rfl rfl rfl)))
      · refine h0.trans ((h _ _ _).trans ((Go.config (C := C) _ m).trans (Go.trans (.run ⟨_, S.log, S.step, S.effs, S.tasks⟩ _ _ _ _ _ _ _ ?_) (.setMgr _ _ _ (fun _ => rfl)))))
        intro _ k e; cases e; exact hm
  · unfold transitionIn resetRun at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact h | (rw [effs_run] at h; exact h)

theorem gs_out (p : Nat) (S : St F) (m : Nat) : Gs M S (transitionOut C p S m) := by
  refine ⟨?_, Nat.le_of_eq (transitionOut_len p S m).symm, fun k h => .inl ?_⟩
  · unfold transitionOut
    split
    · exact .refl _
    split
    · exact .refl _
    rename_i x hx
    have h0 : Go M S.u ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) := .of_eq rfl rfl rfl
    dsimp only
    generalize ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u0 at h0 ⊢
    split
    · exact (Go.decr _ _).trans (.setMgr _ _ _ (fun _ => rfl))
    · split
      · exact h0.trans ((Go.config (C := C) _ m).trans (.of_eq rfl rfl rfl))
      · exact h0.trans ((Go.config (C := C) _ m).trans (Go.trans (.run ⟨_, S.log, S.step, S.effs, S.tasks⟩ _ _ _ _ _ _ _ (fun h => by cases h)) (.setMgr _ _ _ (fun _ => rfl))))
  · unfold transitionOut at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact h | (rw [effs_run] at h; exact h)

theorem gs_foldl {β : Type} (f : St F → β → St F) : ∀ (l : List β) (S : St F), (∀ S, ∀ b ∈ l, Gs M S (f S b)) → Gs M S (l.foldl f S)
  | [], S, _ => .refl S
  | b :: l, S, h => by
    rw [List.foldl_cons]
    exact (h S b (List.mem_cons_self ..)).trans (gs_foldl f l _ (fun S b hb => h S b (List.mem_cons_of_mem _ hb)))

theorem gs_anim (S : St F) (iid a f t : Nat) : Gs M S (applyAnimation C S iid a f t) := by
  have h1 : Go M S.u (stopAnim S.u iid) := by
    unfold stopAnim; split
    · exact (Go.abort _ _).trans (.of_eq rfl rfl rfl)
    · exact .refl _
  refine ⟨?_, Nat.le_of_eq (animate_len S iid a f t).symm, fun k h => .inl ?_⟩
  · unfold applyAnimation
    dsimp only
    split
    · exact h1
    · exact h1.trans (Go.trans (.run { S with u := stopAnim S.u iid } _ _ _ _ _ _ _ (fun _ k e => by cases e)) (.of_eq rfl rfl rfl))
  · unfold applyAnimation at h
    dsimp only at h
    split at h
    · exact h
    · rw [effs_run] at h; exact h

theorem gs_items (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) : Gs M S (animateItems C S a old ks us) := by
  unfold animateItems
  apply gs_foldl
  intro S k _
  repeat' split
  all_goals first | exact gs_anim _ _ _ _ _ | exact .refl _

/-- Content that is created: no run, and the scheduled intros are of new managers. -/
def Nw (u : UState F) (r : UState F × List Nat) : Prop := r.1.now = u.now ∧ r.1.runs = u.runs ∧ u.mgrs.length ≤ r.1.mgrs.length ∧ (∀ m ∈ r.2, u.mgrs.length ≤ m) ∧
  ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → r.1.mgrs[m]? = some y

theorem Nw.seq {u u1 u2 : UState F} {a c : List Nat} (h1 : Nw u (u1, a)) (h2 : Nw u1 (u2, c)) : Nw u (u2, a ++ c) :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1, fun m h => by
    rcases List.mem_append.mp h with h | h
    · exact h1.2.2.2.1 m h
    · exact Nat.le_trans h1.2.2.1 (h2.2.2.2.1 m h), fun m y h => h2.2.2.2.2 m y (h1.2.2.2.2 m y h)⟩
theorem Nw.nil {u u1 : UState F} (h1 : u1.now = u.now) (h2 : u1.runs = u.runs) (h3 : u1.mgrs = u.mgrs) : Nw u (u1, []) :=
  ⟨h1, h2, by rw [h3]; exact Nat.le_refl _, (fun _ h => by cases h), (fun m y h => by rw [h3]; exact h)⟩

theorem nw_el (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) (dirs : List UDir) (inn : Option Bool) :
    Nw S ((MotionU.newMgrs (MotionU.newEl S id path td).1 (MotionU.newEl S id path td).2 dirs inn).1,
      (MotionU.newMgrs (MotionU.newEl S id path td).1 (MotionU.newEl S id path td).2 dirs inn).2.2) := by
  refine ⟨rfl, rfl, by simp [MotionU.newMgrs, MotionU.newEl], fun m h => ?_, fun m y h => ?_⟩
  rotate_left
  · show (S.mgrs ++ _)[m]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  simp only [MotionU.newMgrs, MotionU.newEl, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact Nat.le_add_left _ _

theorem nw_instL : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    Nw S ((MotionU.instL C.u S inn path ns).1, (MotionU.instL C.u S inn path ns).2.2)
  | [], inn, path, S => by simp only [MotionU.instL]; exact .nil rfl rfl rfl
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    exact ((nw_el S id path td dirs inn).seq (nw_instL kids _ _ _)).seq (nw_instL rest _ _ _)
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    split
    · exact (nw_instL kids _ _ _).seq (nw_instL rest _ _ _)
    · exact (Nw.nil rfl rfl rfl).seq (nw_instL rest _ _ _)
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    exact (nw_instL kids _ _ _).seq (nw_instL rest _ _ _)
  | .each id v body :: rest, inn, path, S => by
    simp only [MotionU.instL]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), Nw S (P.1, P.2.2) →
        Nw S ((ks.foldl (fun acc k =>
          ((MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.snd)) P).1, (ks.foldl (fun acc k =>
          ((MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (MotionU.instL C.u acc.fst (some false) (path ++ [k]) body).2.snd)) P).2.2) := by
      intro ks
      induction ks with
      | nil => intro P h; exact h
      | cons k ks ih => intro P h; simp only [List.foldl_cons]; exact ih _ (h.seq (nw_instL body _ _ _))
    exact (key _ (S, [], []) (.nil rfl rfl rfl)).seq (nw_instL rest _ _ _)
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    split
    · exact ((nw_el S id _ td dirs inn).seq (nw_instL kids _ _ _)).seq (nw_instL rest _ _ _)
    · exact (Nw.nil rfl rfl rfl).seq (nw_instL rest _ _ _)
  | .later kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    exact nw_instL rest _ _ _
  | .nested :: rest, inn, path, S => by
    simp only [MotionU.instL]
    have := (Nw.nil (u := S) (u1 := { S with ie := if C.u.restoreAfterNested = true then S.ie else true }) rfl rfl rfl).seq (nw_instL rest inn path _)
    simpa using this

theorem gs_create (S : St F) (inn : Option Bool) (path : List Nat) (t : List UNode) : Gs M S (create C S inn path t).1 := by
  obtain ⟨a, b, c, d, e⟩ := nw_instL (C := C) t inn path S.u
  exact ⟨.of_dir a b (fun m y h => ⟨y, e m y h, rfl⟩), c, fun m h => (List.mem_append.mp h).imp id (d m)⟩

/-- The managers of units that are being removed inside `l`. -/
def Lm (M : Nat → Prop) (l : List It) : Prop := ∀ kids, .lv kids ∈ l → ∀ m ∈ mansI (itsL kids), M m

theorem gs_pause (g : Option Nat) (S : St F) (u : IUnit) : Gs M S (pauseUnit C g S u).1 := by
  obtain ⟨k, st, g', kids⟩ := u
  have h0 : Gs M S { S with u := { S.u with pends := S.u.pends ++ [⟨(tOfL S.u true kids).length, true, (tOfL S.u true kids).isEmpty, S.u.view⟩] } } :=
    ⟨.of_eq rfl rfl rfl, Nat.le_refl _, fun _ h => .inl h⟩
  exact h0.trans (gs_foldl (transitionOut C S.u.pends.length) _ _ (fun S m _ => gs_out _ S m))

theorem gs_resume (S : St F) (u : IUnit) (h : Lm M (itsU [u])) : Gs M S (resumeUnit C S u).1 := by
  obtain ⟨k, st, g', kids⟩ := u
  cases st with
  | on => exact .refl _
  | leaving p =>
    have h0 : Gs M S { S with u := S.u.setPend p (fun x => { x with live := false }) } := ⟨.of_eq rfl rfl rfl, Nat.le_refl _, fun _ h => .inl h⟩
    refine h0.trans (gs_foldl (transitionIn C) _ _ (fun S m hm => gs_in S m ?_))
    exact h kids (by simp [itsU, lvI]) m (tOfL_sub _ _ _ _ hm)

/-- `mapU` with an operation that keeps the content of a unit, or performs only steps of this kind. -/
theorem gs_mapU {f : St F → IUnit → St F × IUnit} : ∀ (us : List IUnit) (S : St F), (∀ S, ∀ u ∈ us, Gs M S (f S u).1) → Gs M S (mapU f S us).1
  | [], S, _ => .refl S
  | u :: us, S, h => by
    simp only [mapU]
    exact (h S u (List.mem_cons_self ..)).trans (gs_mapU us _ (fun S v hv => h S v (List.mem_cons_of_mem _ hv)))

theorem kids_mapU {f : St F → IUnit → St F × IUnit} (hf : ∀ S u, (f S u).2.kids = u.kids) : ∀ (us : List IUnit) (S : St F),
    ∀ v ∈ (mapU f S us).2, ∃ u ∈ us, v.kids = u.kids
  | [], _, v, h => by simp [mapU] at h
  | u :: us, S, v, h => by
    simp only [mapU] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨u, List.mem_cons_self .., hf S u⟩
    · obtain ⟨w, a, b⟩ := kids_mapU hf us _ v h
      exact ⟨w, List.mem_cons_of_mem _ a, b⟩

theorem gs_addU {create : St F → Val → St F × List INode} (hc : ∀ S k, Gs M S (create S k).1) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), Gs M S (addU create S us ks).1
  | [], S, _ => .refl S
  | k :: ks, S, us => by
    unfold addU
    split
    · exact gs_addU hc ks S us
    · exact (hc S k).trans (gs_addU hc ks _ _)

theorem Lm.unit {us : List IUnit} (h : Lm M (itsU us)) {u : IUnit} (hu : u ∈ us) : Lm M (itsU [u]) ∧ Lm M (itsL u.kids) := by
  have h1 : Lm M (itsU [u]) := by
    obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
    intro k hk
    refine h k ?_
    rw [itsU_append, itsU_cons]
    exact List.mem_append_right _ (List.mem_append_left _ hk)
  refine ⟨h1, fun k hk => h1 k ?_⟩
  obtain ⟨a, st, g, kids⟩ := u
  simp only [itsU, List.append_nil]
  exact List.mem_append_right _ hk

theorem gs_block {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode} {upd : St F → Val → List INode → St F × List INode}
    (hc : ∀ S k, Gs M S (create S k).1) (hu : ∀ S k ks, Lm M (itsL ks) → Gs M S (upd S k ks).1) (S : St F) (us : List IUnit) (h : Lm M (itsU us)) :
    Gs M S (blockUpd C S want grp create upd us).1 := by
  unfold blockUpd
  dsimp only
  have k1 : ∀ (S : St F) (u : IUnit), (if want.contains u.key then resumeUnit C S u else (S, u)).2.kids = u.kids := by
    intro S u; split
    · obtain ⟨a, st, g, kids⟩ := u; cases st <;> rfl
    · rfl
  have k2 : ∀ (S : St F) (u : IUnit), (if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)).2.kids = u.kids := by
    intro S u; split
    · rfl
    · split
      · obtain ⟨a, st, g, kids⟩ := u; rfl
      · rfl
  have g1 := gs_mapU (M := M) (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) us S (fun S u hu => by
    split
    · exact gs_resume S u (h.unit hu).1
    · exact .refl _)
  have b1 := kids_mapU (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) k1 us S
  generalize mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us = r1 at g1 b1 ⊢
  have g2 := gs_mapU (M := M) (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) r1.2 r1.1 (fun S u _ => by
    split
    · exact .refl _
    · split
      · exact gs_pause grp S u
      · exact .refl _)
  have b2 := kids_mapU (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) k2 r1.2 r1.1
  generalize mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) r1.1 r1.2 = r2 at g2 b2 ⊢
  refine ((g1.trans g2).trans (gs_mapU r2.2 r2.1 (fun S v hv => ?_))).trans (gs_addU hc _ _ _)
  obtain ⟨w, a, b⟩ := b2 v hv
  obtain ⟨u, c, d⟩ := b1 w a
  split
  · exact hu _ _ _ (by rw [b, d]; exact (h.unit c).2)
  · exact .refl _

theorem gs_updL : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), Lm M (itsL is) → Gs M S (updL C S path t is).1
  | [], S, path, is, _ => by rw [updL]; exact .refl _
  | t :: ts, S, path, [], _ => by cases t <;> simp only [updL] <;> exact .refl _
  | t :: ts, S, path, i :: is, h => by
    have hr : Lm M (itsL is) := fun k hk => h k (by rw [itsL_cons]; exact List.mem_append_right _ hk)
    have hi : Lm M (itsL [i]) := fun k hk => h k (by rw [itsL_cons]; exact List.mem_append_left _ hk)
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | el iid ms kids =>
        simp only [updL]
        exact (gs_updL kidsT _ _ _ (fun k hk => hi k (by simp [itsL, hk]))).trans (gs_updL ts _ _ _ hr)
      | slot sc us => simp only [updL]; exact gs_updL ts _ _ _ hr
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact gs_updL ts _ _ _ hr
      | slot sc us =>
        simp only [updL]
        exact (gs_block (fun S k => gs_create S _ _ _) (fun S k ks hk => gs_updL kidsT _ _ _ hk) _ _ (fun k hk => hi k (by simp [itsL, hk]))).trans (gs_updL ts _ _ _ hr)
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact gs_updL ts _ _ _ hr
      | slot sc us =>
        simp only [updL]
        exact (gs_block (fun S k => gs_create S _ _ _) (fun S k ks hk => gs_updL kidsT _ _ _ hk) _ _ (fun k hk => hi k (by simp [itsL, hk]))).trans (gs_updL ts _ _ _ hr)
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact gs_updL ts _ _ _ hr
      | slot sc us =>
        simp only [updL]
        refine Gs.trans ?_ (gs_updL ts _ _ _ hr)
        have h := Gs.trans (S1 := S) (S2 := { S with u := { S.u with ngroups := S.u.ngroups + 1 } }) ⟨.of_eq rfl rfl rfl, Nat.le_refl _, fun _ h => .inl h⟩
          (gs_block (C := C) (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups) (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
            (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) (fun S k => gs_create S _ _ _) (fun S k ks hk => gs_updL kidsT _ _ _ hk)
            { S with u := { S.u with ngroups := S.u.ngroups + 1 } } us (fun k hk => hi k (by simp [itsL, hk])))
        split
        · exact h.trans (gs_items _ _ _ _ _)
        · exact h
    | dyn id v dirs td kidsT => simp only [updL]; exact gs_updL ts _ _ _ hr
    | later kidsT => simp only [updL]; exact gs_updL ts _ _ _ hr
    | nested => simp only [updL]; exact gs_updL ts _ _ _ hr

/-! ## Destruction, the microtasks and the clock -/

theorem go_destroyFold : ∀ (l : List Nat) (u : UState F), Go M u (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u)
  | [], u => .refl u
  | m :: l, u => by
    rw [List.foldl_cons]
    refine Go.trans ?_ (go_destroyFold l _)
    dsimp only
    split
    · exact ((Go.abortOpt _ _).trans (.abortOpt _ _)).trans (.setMgr _ _ _ (fun _ => rfl))
    · exact .setMgr _ _ _ (fun _ => rfl)

theorem go_destroyEl (u : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) : Go M u (MotionU.destroyEl u v iid ms) := by
  unfold MotionU.destroyEl
  refine (go_destroyFold ms u).trans ?_
  dsimp only
  generalize List.foldl _ u ms = u1
  cases u1.anims.lookup iid with
  | none => dsimp only; split <;> exact .of_eq rfl rfl rfl
  | some r => dsimp only; split <;> exact (Go.abort u1 r).trans (.of_eq rfl rfl rfl)

mutual
theorem go_destroyL (v : List (Nat × Val)) : ∀ (l : List INode) (u : UState F), Go M u (MotionU.destroyL u v l)
  | [], u => by rw [MotionU.destroyL]; exact .refl u
  | .el iid ms kids :: l, u => by rw [MotionU.destroyL]; exact ((go_destroyEl u v iid ms).trans (go_destroyL v kids _)).trans (go_destroyL v l _)
  | .slot sc us :: l, u => by rw [MotionU.destroyL]; exact (go_destroyU v us u).trans (go_destroyL v l _)
theorem go_destroyU (v : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F), Go M u (MotionU.destroyU u v l)
  | [], u => by rw [MotionU.destroyU]; exact .refl u
  | .mk k st g kids :: l, u => by
    cases st with
    | on => rw [MotionU.destroyU]; exact (go_destroyL v kids _).trans (go_destroyU v l _)
    | leaving p =>
      rw [MotionU.destroyU]
      have h0 : Go M u (u.setPend p (fun x => { x with live := false })) := .of_eq rfl rfl rfl
      exact (h0.trans (go_destroyL v kids _)).trans (go_destroyU v l _)
end

mutual
theorem go_sweepL : ∀ (l : List INode) (u : UState F), Go M u (MotionU.sweepL u l).1
  | [], u => by rw [MotionU.sweepL]; exact .refl u
  | .el iid ms kids :: l, u => by rw [MotionU.sweepL]; exact (go_sweepL kids u).trans (go_sweepL l _)
  | .slot sc us :: l, u => by rw [MotionU.sweepL]; exact (go_sweepU us us u).trans (go_sweepL l _)
theorem go_sweepU : ∀ (l all : List IUnit) (u : UState F), Go M u (MotionU.sweepU u all l).1
  | [], all, u => by rw [MotionU.sweepU]; exact .refl u
  | .mk k st g kids :: l, all, u => by
    rw [MotionU.sweepU]
    split
    · exact (go_destroyL _ kids u).trans (go_sweepU l all _)
    · exact (go_sweepL kids u).trans (go_sweepU l all _)
end

theorem go_sweep (u : UState F) : Go M u (MotionU.sweep u) := (go_sweepL u.tree u).trans (.of_eq rfl rfl rfl)
theorem go_failCheck (u : UState F) : Go M u (MotionU.failCheck u) := by
  unfold MotionU.failCheck
  split
  · exact (go_destroyL _ _ _).trans (.of_eq rfl rfl rfl)
  · exact .refl u

theorem go_doTask {S : St F} {t : Task} {P : List Task} (h : I C S (t :: P) none) : Go M S.u (doTask C S t).u := by
  obtain ⟨x, hx, hd, -, -⟩ := h.ts t (List.mem_cons_self ..)
  unfold doTask
  simp only [UState.run?, hx]
  split
  · exact .refl _
  · rename_i hab
    have hw : Wt S.u t.run := by
      intro y hy
      rw [hx] at hy; cases hy
      rcases hd with hd | hd
      · exact absurd hd hab
      · exact hd.1
    split
    · exact (Go.deact S.u x.cp).trans (.launch ⟨deactCp S.u x.cp, S.log, S.step, S.effs, S.tasks⟩ _ (hw.deact _))
    · split
      · exact .setRun _ _ _ (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h => .inl h) (fun _ _ h => h)
      · exact .refl _

theorem go_drainL : ∀ (l : List Task) (S : St F), I C S (l ++ S.tasks) none → Go M S.u (l.foldl (doTask C) S).u
  | [], S, _ => .refl _
  | t :: l, S, h => by
    rw [List.foldl_cons]
    exact (go_doTask h).trans (go_drainL l _ (doTask_ok h).1)

theorem go_drain {S : St F} (h : I C S S.tasks none) : Go M S.u (drain C S).u := by
  have one : ∀ {S : St F}, I C S S.tasks none → Go M S.u (drain1 C S).u := fun {S} h =>
    go_drainL S.tasks { S with tasks := [] } (by
      show I C { S with tasks := [] } (S.tasks ++ []) none
      rw [List.append_nil]; exact h.same rfl rfl rfl)
  exact (one h).trans (one (drain1_ok h).1)

theorem go_settle (T : F) : ∀ (fuel : Nat) (S : St F), S.u.now = T → Go M S.u (settle C S T fuel).u
  | 0, S, _ => .refl _
  | fuel + 1, S, hT => by
    simp only [settle]
    split
    · exact .refl _
    · rename_i r d hn
      obtain ⟨hdT, ⟨x, hx, -, hdue⟩, -⟩ := MotionU.Rows091321.nextDue_min S.u T hn
      have h0 : Go M S.u ({ S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } : UState F) := .of_eq hT.symm rfl rfl
      generalize hS1 : ({ S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } : St F) = S1
      have e1 : ({ S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } : UState F) = S1.u := by rw [← hS1]
      have hx1 : S1.u.runs[r]? = some x := by rw [← hS1]; exact hx
      have n1 : S1.u.now = T := by rw [← hS1]
      rw [e1] at h0
      have h1 : Go M S1.u (stepAt C S1 r).u := by
        unfold stepAt
        simp only [UState.run?, hx1]
        rcases hdue with hp | ⟨tm, hp, he⟩
        · rw [hp]
          dsimp only
          unfold startRun
          simp only [UState.run?, hx1]
          exact .start _ _ (fun y hy => by rw [hx1] at hy; cases hy; exact ⟨_, hp⟩)
        · rw [hp]
          dsimp only
          unfold finishRun
          simp only [UState.run?, hx1]
          refine .finish _ _ (fun y tm' hy hp' => ?_)
          rw [hx1] at hy; cases hy
          rw [hp] at hp'; cases hp'
          rw [n1, he]; exact hdT
      have h2 := (h0.trans h1).trans (go_sweep (M := M) (stepAt C S1 r).u)
      exact h2.trans (go_settle T fuel { stepAt C S1 r with u := MotionU.sweep (stepAt C S1 r).u } (h2.now.trans hT))

/-- The end of a flush, for the managers of the scheduled intros. -/
theorem go_finish {S : St F} (i : I C S S.tasks none) (h : ∀ m ∈ S.effs, M m) : Go M S.u (finish C S).u := by
  have h1 : Go M S.u (runEffs C S).u := by
    refine Gs.g (Gs.trans (S2 := { S with effs := [] }) ⟨.of_eq rfl rfl rfl, Nat.le_refl _, fun _ h => by cases h⟩ (gs_foldl _ _ _ (fun S m hm => gs_in S m (h m ?_))))
    simpa using (List.mem_filter.mp hm).2
  unfold finish
  dsimp only
  have o1 : Ok C S { runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } :=
    (runEffs_ok S).trans (.u ((q_failCheck _).trans (q_sweep _)) rfl rfl rfl)
  have g1 : Go M S.u (MotionU.sweep (MotionU.failCheck (runEffs C S).u)) := (h1.trans (go_failCheck _)).trans (go_sweep _)
  have g2 := g1.trans (go_drain (M := M) (o1 i).1)
  generalize drain C _ = S2 at g2 ⊢
  exact (g2.trans (go_sweep _)).trans (go_settle (MotionU.sweep S2.u).now _ { S2 with u := MotionU.sweep S2.u } rfl)

/-- **What a flush does** (see the head of the file), for every reachable state: a run that plays goes on, and the managers that
    get a new intro are in units that were being removed, or new. -/
theorem flush_go {S : St F} (h : Reach C S) (writes : List (Nat × Val)) :
    Go (fun m => (∃ kids, .lv kids ∈ itsL S.u.tree ∧ m ∈ mansI (itsL kids)) ∨ S.u.mgrs.length ≤ m) S.u (flush C S writes).u := by
  obtain ⟨i, -, ht⟩ := reach_ok h
  unfold flush
  dsimp only
  generalize List.foldl _ _ writes = view
  have i1 : I C ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) S.tasks none := by
    rw [ht]; exact i.clock rfl rfl rfl (Std.le_refl _) (Nat.le_succ _)
  split
  · exact .of_eq rfl rfl rfl
  · have g := gs_updL (C := C) (M := fun m => (∃ kids, .lv kids ∈ itsL S.u.tree ∧ m ∈ mansI (itsL kids)) ∨ S.u.mgrs.length ≤ m) C.prog
      { S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } [] S.u.tree
      (fun kids hk m hm => .inl ⟨kids, hk, hm⟩)
    obtain ⟨i2, -⟩ := updL_ok (C := C) C.prog [] S.u.tree _ i1
    generalize updL C _ [] C.prog S.u.tree = p at g i2 ⊢
    obtain ⟨i3, -⟩ := Ok.u (C := C) (S := p.1) (S' := { p.1 with u := { p.1.u with tree := p.2 } }) (.of_eq rfl rfl rfl) rfl rfl rfl i2
    have g0 : Go (fun m => (∃ kids, .lv kids ∈ itsL S.u.tree ∧ m ∈ mansI (itsL kids)) ∨ S.u.mgrs.length ≤ m) S.u
        { S.u with env := writes.reverse ++ S.u.env, view, ie := true } := .of_eq rfl rfl rfl
    refine (g0.trans g.g).trans (Go.trans (u2 := { p.1.u with tree := p.2 }) (.of_eq rfl rfl rfl) (go_finish i3 (fun m hm => ?_)))
    rcases g.ef m hm with hm | hm
    · cases hm
    · exact .inr hm

/-- **What an animation frame does**: a run that plays goes on until its end is due, and no manager gets a new intro. -/
theorem frame_go (S : St F) (T : F) : Go (fun _ => False) ({ S.u with now := T } : UState F) (frame C S T).u := by
  unfold frame
  dsimp only
  have key : ∀ (l : List Nat) (S : St F), (l.foldl (tickRun C T) S).u = S.u := by
    intro l
    induction l with
    | nil => intro S; rfl
    | cons r l ih => intro S; rw [List.foldl_cons, ih, tickRun_eq]; rfl
  rw [key]
  exact go_settle T _ { S with step := S.step + 1, u := { S.u with now := T } } rfl

/-! ## The requirements -/

/-- **A flush does not disturb a run that plays**: in every reachable state, a run that is not aborted and plays is after any flush in the
    same playback, with the same start, start progress and duration. -/
theorem flush_plays {S : St F} (h : Reach C S) (writes : List (Nat × Val)) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hab : x.aborted = false)
    {tm : Timing F} (hp : x.phase = .play tm) : ∃ x', (flush C S writes).u.run? r = some x' ∧ Idn x x' ∧ x'.phase = .play tm := by
  obtain ⟨x', hx', h1⟩ := (flush_go h writes).ph r x tm hx hp
  obtain ⟨x2, hx2, hid⟩ := (flush_old h writes).1 r x hx
  rw [show (flush C S writes).u.run? r = some x' from hx'] at hx2; cases hx2
  refine ⟨x', hx', hid, ?_⟩
  rcases h1 with h1 | ⟨-, h1⟩
  · exact h1
  · have := (MotionU.Liveness.nextDue_none S.u S.u.now (reach_ok h).2.1 r x hx hab).2 tm hp
    grind

/-- **A run that plays comes to its end only when it is due**: an animation frame at `T` leaves it in the same playback, or it has
    finished and its end was at or before `T`. This holds whether or not it has a `tick` function. -/
theorem frame_plays {S : St F} {T : F} {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {tm : Timing F} (hp : x.phase = .play tm) :
    ∃ x', (frame C S T).u.run? r = some x' ∧ (x'.phase = .play tm ∨ (x'.phase = .fin ∧ tm.endsAt ≤ T)) :=
  (frame_go (C := C) S T).ph r x tm hx hp

/-- **The run being reversed is not disturbed while the reversing run waits** (transition.reverse.delay), also by flushes. In every reachable state the counterpart
    `c` of a run `r` that waits is not aborted (`Done`: or it had no delay and duration), and when it plays, any flush leaves it in the same playback;
    an animation frame does so until its end is due. -/
theorem delay_keeps {S : St F} (h : Reach C S) {r : Nat} {x : URun F} {a : F} (hx : S.u.run? r = some x) (hp : x.phase = .wait a)
    (hab : x.aborted = false) {c : Nat} (hc : x.cp = some c) : ∃ w, S.u.run? c = some w ∧ (w.aborted = false ∨ Done C w) ∧ ∀ tm, w.phase = .play tm →
      (∀ writes, ∃ w', (flush C S writes).u.run? c = some w' ∧ w'.phase = .play tm) ∧
      ∀ T, ∃ w', (frame C S T).u.run? c = some w' ∧ (w'.phase = .play tm ∨ (w'.phase = .fin ∧ tm.endsAt ≤ T)) := by
  obtain ⟨-, w, hw, -, -, c1⟩ := I.cps (reach_ok h).1 r x c hx hc
  have hu : w.aborted = false ∨ Done C w := by
    cases hi : x.intro with
    | true => exact .inl ((reach_rest h).v.c r x a c w hx hp hab hi hc (by simp) hw)
    | false => exact (reach_d h).a r x a c w hx hp hab hi hc hw
  refine ⟨w, hw, hu, fun tm hpl => ⟨fun writes => ?_, fun T => frame_plays hw hpl⟩⟩
  have hna : w.aborted = false := by
    rcases hu with hu | hu
    · exact hu
    · rw [hu.1] at hpl; cases hpl
  obtain ⟨w', a, -, b⟩ := flush_plays h writes hw hna hpl
  exact ⟨w', a, b⟩

/-- **The removal of content does not touch the intro of an `in:` directive** (transition.inout.continue), for whole flushes. In every reachable state, let the element `iid` be
    in shown content, `m` one of its `in:` directives and `i` the last run of `m`. After any flush that does not destroy the element, also one that removes its content, `i` is
    still the last run of `m`: the flush has requested no other one. It has not been deactivated and not been aborted before its end, and if
    it was playing, it is in the same playback. -/
theorem in_untouched {S : St F} (h : Reach C S) (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) {iid : Nat} {ms : List Nat}
    (hs : Shn S.u.tree iid ms) {m : Nat} (hms : m ∈ ms) {y : UMgr} (hy : S.u.mgr? m = some y) (ho : y.dir.isOut = false)
    (hin : m ∈ mansI (itsL (flush C S writes).u.tree)) {i : Nat} {x : URun F} (hx : S.u.run? i = some x) (hxm : x.mgr = some m)
    (hlast : ∀ (j : Nat) (z : URun F), i < j → S.u.run? j = some z → z.mgr ≠ some m) :
    ∃ x', (flush C S writes).u.run? i = some x' ∧ Idn x x' ∧ x'.intro = true ∧ x'.active = true ∧ (x'.phase = .fin ∨ x'.aborted = false) ∧
      (∀ tm, x.phase = .play tm → x'.phase = .play tm) ∧
      ∀ (j : Nat) (z : URun F), i < j → (flush C S writes).u.run? j = some z → z.mgr ≠ some m := by
  have h' := h.flush writes
  have hf0 := flush_failed writes hf
  have hmt : m ∈ mansI (itsL S.u.tree) := mem_mansI.mpr ⟨iid, ms, shn_man hs, hms⟩
  obtain ⟨y1, hy1, e1⟩ := (flush_old h writes).2 m y hy
  have dir1 : y1.dir = y.dir := by
    obtain ⟨y2, hy2, e⟩ := (flush_go h writes).dr m y hy
    rw [show (flush C S writes).u.mgr? m = some y2 from hy2] at hy1; cases hy1; exact e
  have last' : ∀ (j : Nat) (z : URun F), i < j → (flush C S writes).u.run? j = some z → z.mgr ≠ some m := by
    intro j z hj hz hzm
    obtain ⟨y2, hy2, -, a2, -⟩ := direction h' hz hzm
    rw [hy1] at hy2; cases hy2
    have hzi : z.intro = true := by
      cases hh : z.intro with
      | true => rfl
      | false => have := a2 hh; rw [dir1, ho] at this; cases this
    rcases (flush_go h writes).nr j z m hz hzm hzi with (⟨kids, hk, hm⟩ | hm) | ⟨z0, hz0, b1, -⟩
    · exact shn_lv hs (reach_rest h).ti.1 m hms kids hk hm
    · have := (List.getElem?_eq_some_iff.mp hy).1; omega
    · exact hlast j z0 hj hz0 b1
  obtain ⟨x', hx', hid⟩ := (flush_old h writes).1 i x hx
  obtain ⟨a1, a2, a3, -⟩ := in_continues h' hf hin hy1 (by rw [dir1]; exact ho) hx' (hid.2.1.trans hxm) last'
  refine ⟨x', hx', hid, a1, a2, a3, fun tm hp => ?_, last'⟩
  obtain ⟨-, -, b, -⟩ := in_continues h hf0 hmt hy ho hx hxm hlast
  have hna : x.aborted = false := by
    rcases b with b | b
    · rw [hp] at b; cases b
    · exact b
  obtain ⟨x2, hx2, -, c⟩ := flush_plays h writes hx hna hp
  rw [hx'] at hx2; cases hx2; exact c

/-- The same for an animation frame, in shown content and in content that is being removed: the last run of an `in:` directive stays the last one. With
    `in_continues`, applied to the state after the frame, and `frame_plays` it plays to its end while the element is in the tree. -/
theorem in_frames {S : St F} (h : Reach C S) {T : F} (hT : S.u.now ≤ T) {m : Nat} {y : UMgr} (hy : (frame C S T).u.mgr? m = some y) (ho : y.dir.isOut = false) {i : Nat}
    (hlast : ∀ (j : Nat) (z : URun F), i < j → S.u.run? j = some z → z.mgr ≠ some m) :
    ∀ (j : Nat) (z : URun F), i < j → (frame C S T).u.run? j = some z → z.mgr ≠ some m := by
  intro j z hj hz hzm
  obtain ⟨y2, hy2, -, a2, -⟩ := direction (h.frame T hT) hz hzm
  rw [hy] at hy2; cases hy2
  have hzi : z.intro = true := by
    cases hh : z.intro with
    | true => rfl
    | false => have := a2 hh; rw [ho] at this; cases this
  rcases (frame_go (C := C) S T).nr j z m hz hzm hzi with hm | ⟨z0, hz0, b1, -⟩
  · exact hm
  · exact hlast j z0 hj hz0 b1

/-- **At most one intro of an `in:` directive is in progress** (transition.inout.restart: the intro starts again, it does not run twice): in every
    reachable state, two runs of the directive that are neither aborted nor finished are the same run. So the intro that was in progress is
    aborted when the content is selected again before the new one has finished. -/
theorem in_one {S : St F} (h : Reach C S) {m : Nat} {y : UMgr} (hy : S.u.mgr? m = some y) (ho : y.dir.isOut = false) {i j : Nat} {x z : URun F}
    (hx : S.u.run? i = some x) (hz : S.u.run? j = some z) (hxm : x.mgr = some m) (hzm : z.mgr = some m) (hxa : x.aborted = false) (hza : z.aborted = false)
    (hxp : x.phase ≠ .fin) (hzp : z.phase ≠ .fin) : i = j := by
  have key : ∀ (r : Nat) (w : URun F), S.u.run? r = some w → w.mgr = some m → w.aborted = false → w.phase ≠ .fin → y.introRun = some r := by
    intro r w hw hwm hwa hwp
    obtain ⟨y1, hy1, -, a2, -⟩ := direction h hw hwm
    rw [hy] at hy1; cases hy1
    have hi : w.intro = true := by
      cases hh : w.intro with
      | true => rfl
      | false => have := a2 hh; rw [ho] at this; cases this
    have hac : w.active = true := by
      cases ha : w.active with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨p, hp, e⟩ := reach_rep h r w.cp (by unfold sig; rw [List.getElem?_map, show S.u.runs[r]? = some w from hw, ← ha]; rfl)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        obtain ⟨q, hq, hv⟩ := List.getElem_of_mem hv
        have hv : S.u.runs[q]? = some v := by rw [List.getElem?_eq_getElem hq, hv]
        obtain ⟨-, v', hv', c1, -⟩ := I.cps (reach_ok h).1 q v r hv e
        rw [show S.u.runs[r]? = some w from hw] at hv'; cases hv'
        obtain ⟨y2, hy2, -, -, a3⟩ := direction h hv (c1.symm.trans hwm)
        rw [hy] at hy2; cases hy2
        have := (a3 (by rw [show v.cp = some r from e]; simp)).2
        rw [ho] at this; cases this
    obtain ⟨y2, hy2, e⟩ := (reach_rest h).v.n r w m hw hi hwm hwa hac hwp (by simp)
    rw [show S.u.mgrs[m]? = some y from hy] at hy2; cases hy2; exact e
  have a := key i x hx hxm hxa hxp
  have b := key j z hz hzm hza hzp
  rw [a] at b; cases b; rfl

end SvelteRender.Pkg13Transitions07
