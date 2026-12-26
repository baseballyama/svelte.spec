/-
  Annex D.6 (SvelteRender), work package 15-components-10: the outros of a removal that was not cancelled are never aborted or
  replaced before they have finished.

  `Fn S` says it for a state: a run that reports to a live removal has finished, or its [[OnFinish]] is active and it is not aborted. So a
  removal ends because its outros have finished, and not because something stopped them. Every operation of the machine keeps
  `Fn`; `IQ` is what it needs about the managers: the [[IntroRun]] of a manager reports to no removal.
-/
import SvelteRender.Pkg15Components10Fit

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- The run has finished, or it is active and not aborted. -/
def Fine (x : URun F) : Prop := x.phase.isFin = true ∨ (x.active = true ∧ x.aborted = false)

/-- Every run that reports to a live removal is `Fine`. -/
def Fn (S : UState F) : Prop := ∀ (r : Nat) (x : URun F) (q : Nat), S.runs[r]? = some x → x.pend = some q → liveb S q = true → Fine x

/-- The [[IntroRun]] of a manager is a run that reports to no removal. -/
def IQ (S : UState F) : Prop := ∀ (m : Nat) (y : UMgr) (r : Nat), S.mgrs[m]? = some y → y.introRun = some r →
  r < S.runs.length ∧ ∀ x, S.runs[r]? = some x → x.pend = none

theorem IQ.of_good {S : UState F} (g : Good S) : IQ S := fun m y r hy hr => ⟨g.iv m y r hy hr, fun x hx => g.iq m y r x hy hr hx⟩

theorem IQ.quiet {S : UState F} (h : IQ S) {m : Nat} {y : UMgr} (hy : S.mgrs[m]? = some y) : ∀ r, y.introRun = some r → Live.Quiet S r :=
  fun r hr => Live.Quiet.of_pend (h m y r hy hr).2

/-- Both facts. -/
def Hn (S : UState F) : Prop := Fn S ∧ IQ S

theorem Hn.eq {S S' : UState F} (h : Hn S) (h1 : S'.runs = S.runs := by rfl) (h2 : S'.mgrs = S.mgrs := by rfl) (h3 : S'.pends = S.pends := by rfl) :
    Hn S' := by
  refine ⟨fun r x q hx hp hl => h.1 r x q (by rw [← h1]; exact hx) hp (by simpa [liveb, h3] using hl), fun m y r hy hr => ?_⟩
  rw [h1]; exact h.2 m y r (by rw [← h2]; exact hy) hr

theorem Hn.setRun {S : UState F} (h : Hn S) (r : Nat) (f : URun F → URun F) (hp : ∀ x, (f x).pend = x.pend)
    (hf : ∀ x q, S.runs[r]? = some x → x.pend = some q → liveb S q = true → Fine x → Fine (f x)) : Hn (S.setRun r f) := by
  refine ⟨fun i y q hy hq hl => ?_, fun m y i hy hi => ?_⟩
  · have hl : liveb S q = true := hl
    obtain ⟨x, hx, e | ⟨e1, e2⟩⟩ := setRun_get S r f i y hy
    · subst e; exact h.1 i y q hx hq hl
    · subst e1; subst e2
      rw [hp] at hq
      exact hf x q hx hq hl (h.1 _ x q hx hq hl)
  · obtain ⟨a, b⟩ := h.2 m y i hy hi
    refine ⟨by simpa [UState.setRun] using a, fun z hz => ?_⟩
    obtain ⟨x, hx, e | ⟨e1, e2⟩⟩ := setRun_get S r f i z hz
    · subst e; exact b z hx
    · subst e2; rw [hp]; exact b x hx

/-- A run that is not outstanding for a live removal, and is `Fine`, has finished if it reports to one. -/
theorem fin_of_quiet {S : UState F} {r : Nat} (hq : Live.Quiet S r) {x : URun F} {q : Nat} (hx : S.runs[r]? = some x) (hp : x.pend = some q)
    (hl : liveb S q = true) (hf : Fine x) : x.phase.isFin = true := by
  rcases hf with hf | ⟨a, b⟩
  · exact hf
  · have := hq x hx q hl
    cases e : x.phase.isFin with
    | true => rfl
    | false => simp [outb, hp, a, b, e] at this

theorem Hn.abort {S : UState F} (h : Hn S) {r : Nat} (hq : Live.Quiet S r) : Hn (abortRun S r) :=
  h.setRun r _ (fun _ => rfl) (fun x _ hx hp hl hf => Or.inl (show x.phase.isFin = true from fin_of_quiet hq hx hp hl hf))

theorem Hn.abortOpt {S : UState F} (h : Hn S) {o : Option Nat} (hq : ∀ r, o = some r → Live.Quiet S r) : Hn (abortOpt S o) := by
  cases o with
  | none => exact h
  | some r => exact h.abort (hq r rfl)

theorem Hn.setMgr {S : UState F} (h : Hn S) (m : Nat) (f : UMgr → UMgr)
    (hf : ∀ y, S.mgrs[m]? = some y → ∀ r, (f y).introRun = some r → y.introRun = some r ∨ (r < S.runs.length ∧ ∀ x, S.runs[r]? = some x → x.pend = none)) :
    Hn (S.setMgr m f) := by
  refine ⟨h.1, fun i y r hy hr => ?_⟩
  simp only [UState.setMgr, List.getElem?_modify] at hy
  cases hz : S.mgrs[i]? with
  | none => rw [hz] at hy; simp at hy
  | some z =>
    rw [hz] at hy
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy
    by_cases e : m = i
    · subst e
      rw [ite_eq_left rfl] at hy; subst hy
      rcases hf z hz r hr with h1 | h1
      · exact h.2 m z r hz h1
      · exact h1
    · rw [ite_eq_right e] at hy; subst hy
      exact h.2 i z r hz hr

theorem liveb_decr (S : UState F) (p q : Nat) : liveb (decr S p) q = liveb S q := by
  unfold MotionU.decr
  cases hx : S.pends[p]? with
  | none => rfl
  | some x =>
    simp only
    have key : ∀ f : UPend → UPend, (∀ x, (f x).live = x.live) → liveb (S.setPend p f) q = liveb S q := by
      intro f hf
      simp only [liveb, UState.setPend, List.getElem?_modify]
      cases S.pends[q]? with
      | none => rfl
      | some y => by_cases e : p = q <;> simp [e, hf]
    split
    · split <;> exact key _ (fun _ => rfl)
    · rfl

theorem decr_mgrs (S : UState F) (p : Nat) : (decr S p).mgrs = S.mgrs := by
  unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl

theorem Hn.decr {S : UState F} (h : Hn S) (p : Nat) : Hn (decr S p) := by
  refine ⟨fun r x q hx hp hl => h.1 r x q (by rw [← decr_runs S p]; exact hx) hp (by rw [← liveb_decr S p]; exact hl), fun m y r hy hr => ?_⟩
  rw [decr_runs]; exact h.2 m y r (by rw [← decr_mgrs S p]; exact hy) hr

/-- FinishRun: the run finishes, and the run that is aborted is the [[IntroRun]] of its manager. -/
theorem Hn.finishRun {S : UState F} (h : Hn S) (r : Nat) : Hn (finishRun C S r) := by
  unfold MotionU.finishRun
  cases hx : S.run? r with
  | none => exact h
  | some x =>
    simp only
    have h1 : Hn (S.setRun r (fun x => { x with phase := .fin })) := h.setRun r _ (fun _ => rfl) (fun _ _ _ _ _ _ => Or.inl rfl)
    have h2 : Hn (if (C.cfg x.cfg).tick = true then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro = true then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })) := by split <;> exact h1.eq
    have fr : ∀ y, (if (C.cfg x.cfg).tick = true then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro = true then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })).runs[r]? = some y → y.phase.isFin = true := by
      have e : (if (C.cfg x.cfg).tick = true then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro = true then 1 else 0))
          else S.setRun r (fun x => { x with phase := .fin })).runs = S.runs.modify r (fun x => { x with phase := .fin }) := by split <;> rfl
      intro y hy
      have hx : S.runs[r]? = some x := hx
      rw [e, List.getElem?_modify, hx] at hy
      simp at hy; subst hy; rfl
    generalize (if (C.cfg x.cfg).tick = true then (S.setRun r (fun x => { x with phase := .fin })).addLog x.el (.tick (if x.intro = true then 1 else 0))
        else S.setRun r (fun x => { x with phase := .fin })) = S2 at h2 fr
    split
    · exact h2
    · split
      · -- the run of an animation
        exact Hn.eq (S := MotionU.abortRun S2 r) (h2.setRun r _ (fun _ => rfl) (fun y q hy _ _ _ => Or.inl (fr y hy)))
      · rename_i m _
        split
        · have h3 : Hn (S2.addLog x.el (.event "introend")) := h2.eq
          refine Hn.setMgr ?_ m _ (fun y _ r hr => by cases hr)
          cases hy : (S2.addLog x.el (.event "introend")).mgr? m with
          | none => exact h3
          | some y => exact h3.abortOpt (h3.2.quiet hy)
        · have h3 : Hn (S2.addLog x.el (.event "outroend")) := h2.eq
          split
          · exact h3.decr _
          · exact h3

/-- StartRun of a run that has not finished: its counterpart, which is aborted, is no outstanding outro. -/
theorem Hn.startRun {S : UState F} (h : Hn S) {r : Nat} (hr : ∀ x, S.runs[r]? = some x → x.phase.isFin = false ∧
    ∀ c, x.cp = some c → c ≠ r ∧ Live.Quiet S c) : Hn (startRun C S r) := by
  unfold MotionU.startRun
  cases hx : S.run? r with
  | none => exact h
  | some x =>
    have hx : S.runs[r]? = some x := hx
    obtain ⟨nf, hc⟩ := hr x hx
    simp only
    have h1 : Hn (if x.mgr.isSome = true then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart")) else { S with starts := S.starts ++ [(x.el, S.now)] }) := by
      split <;> exact h.eq
    have e1 : (if x.mgr.isSome = true then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart")) else { S with starts := S.starts ++ [(x.el, S.now)] }).runs = S.runs := by
      split <;> rfl
    have e2 : (if x.mgr.isSome = true then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart")) else { S with starts := S.starts ++ [(x.el, S.now)] }).pends = S.pends := by
      split <;> rfl
    generalize (if x.mgr.isSome = true then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart")) else { S with starts := S.starts ++ [(x.el, S.now)] }) = S1 at h1 e1 e2
    have h2 : Hn (MotionU.abortOpt S1 x.cp) := h1.abortOpt (fun c hc' => (hc c hc').2.of_eq' e1 e2)
    have hx2 : (MotionU.abortOpt S1 x.cp).runs[r]? = some x := by
      cases hcp : x.cp with
      | none => simp only [MotionU.abortOpt]; rw [e1]; exact hx
      | some c =>
        have := (hc c hcp).1
        simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify, e1, hx]
        simp [this]
    generalize MotionU.abortOpt S1 x.cp = S2 at h2 hx2
    have act : ∀ y q, S2.runs[r]? = some y → y.pend = some q → liveb S2 q = true → Fine y → y.active = true ∧ y.aborted = false := by
      intro y q hy _ _ hf
      rw [hx2] at hy; cases hy
      rcases hf with hf | hf
      · rw [nf] at hf; cases hf
      · exact hf
    have fin2 : ∀ (tm : Motion.Timing F) (b1 b2 : Bool), Hn (if tm.dur = 0 then
        MotionU.finishRun C (S2.setRun r (fun y => { y with styled := b1 && !y.intro })) r
        else S2.setRun r (fun y => { y with phase := .play tm, styled := b2 })) := by
      intro tm b1 b2
      split
      · refine Hn.finishRun ?_ r
        exact h2.setRun r _ (fun _ => rfl) (fun y q hy hp hl hf => Or.inr (act y q hy hp hl hf))
      · exact h2.setRun r _ (fun _ => rfl) (fun y q hy hp hl hf => Or.inr (act y q hy hp hl hf))
    exact fin2 _ _ _

/-- A new run, which is active and not aborted. -/
theorem Hn.push {S : UState F} (h : Hn S) (nr : URun F) (ha : nr.active = true) (hb : nr.aborted = false) :
    Hn { S with runs := S.runs ++ [nr] } := by
  refine ⟨fun r x q hx hp hl => ?_, fun m y r hy hr => ?_⟩
  · simp only at hx
    rcases Nat.lt_or_ge r S.runs.length with hr | hr
    · rw [List.getElem?_append_left hr] at hx; exact h.1 r x q hx hp hl
    · rw [List.getElem?_append_right hr] at hx
      cases hj : r - S.runs.length with
      | zero => rw [hj] at hx; simp at hx; subst hx; exact Or.inr ⟨ha, hb⟩
      | succ j => rw [hj] at hx; simp at hx
  · obtain ⟨a, b⟩ := h.2 m y r hy hr
    refine ⟨by simp; omega, fun x hx => b x ?_⟩
    simp only at hx
    rw [List.getElem?_append_left a] at hx; exact hx

/-- RunTransition with a counterpart that is no outstanding outro. The new run is the last one, and it reports to `pend`. -/
theorem Hn.runTransition {S : UState F} (h : Hn S) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → q < S.runs.length ∧ Live.Quiet S q) :
    Hn (runTransition C S el m c d intro cp pend).1 := by
  unfold MotionU.runTransition
  simp only
  have h1 : Hn (if d = true then S.addLog el (.deferred intro) else S) := by split <;> exact h.eq
  have e1 : (if d = true then S.addLog el (.deferred intro) else S).runs = S.runs := by split <;> rfl
  have e2 : (if d = true then S.addLog el (.deferred intro) else S).pends = S.pends := by split <;> rfl
  generalize (if d = true then S.addLog el (.deferred intro) else S) = S1 at h1 e1 e2
  have h2 := h1.push ⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ rfl rfl
  have last : (S1.runs ++ [(⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)])[S1.runs.length]? =
      some ⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ := by simp
  have q2 : ∀ q, cp = some q → q ≠ S1.runs.length ∧
      Live.Quiet ({ S1 with runs := S1.runs ++ [⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩] } : UState F) q := by
    intro q hq
    obtain ⟨a, b⟩ := hcp q hq
    rw [← e1] at a
    refine ⟨by omega, fun x hx p hl => ?_⟩
    simp only at hx
    rw [List.getElem?_append_left a, e1] at hx
    exact b x hx p (by simpa [liveb, e2] using hl)
  generalize hnr : (⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F) = nr at h2 last q2
  have nf : nr.phase.isFin = false := by rw [← hnr]; rfl
  have nc : nr.cp = cp := by rw [← hnr]
  generalize hP : ({ S1 with runs := S1.runs ++ [nr] } : UState F) = P at h2 q2 ⊢
  have last : P.runs[S1.runs.length]? = some nr := by rw [← hP]; exact last
  -- the counterpart is deactivated
  have h3 : Hn (match cp with
      | some q => P.setRun q (fun x => { x with active := false })
      | none => P) := by
    cases cp with
    | none => exact h2
    | some q => exact h2.setRun q _ (fun _ => rfl) (fun x p hx hp hl hf =>
        Or.inl (show x.phase.isFin = true from fin_of_quiet (q2 q rfl).2 hx hp hl hf))
  have hD : ∀ x, (match cp with
      | some q => P.setRun q (fun x => { x with active := false })
      | none => P).runs[S1.runs.length]? = some x → x.phase.isFin = false ∧
      ∀ c, x.cp = some c → c ≠ S1.runs.length ∧ Live.Quiet (match cp with
      | some q => P.setRun q (fun x => { x with active := false })
      | none => P) c := by
    cases cp with
    | none => intro x hx; simp only at hx; rw [last] at hx; cases hx; exact ⟨nf, fun c hc => by rw [nc] at hc; cases hc⟩
    | some q =>
      intro x hx
      have ne := (q2 q rfl).1
      simp only [UState.setRun, List.getElem?_modify, last] at hx
      simp [ne] at hx; subst hx
      refine ⟨nf, fun c hc => ?_⟩
      rw [nc] at hc; cases hc
      refine ⟨ne, fun y hy p _ => ?_⟩
      obtain ⟨z, hz, e | ⟨-, e⟩⟩ := setRun_get P q _ q y hy
      · simp only [UState.setRun, List.getElem?_modify, hz] at hy
        simp at hy; rw [← hy]; simp [outb]
      · rw [e]; simp [outb]
  have key : ∀ D : UState F, Hn D → (∀ x, D.runs[S1.runs.length]? = some x → x.phase.isFin = false ∧
      ∀ c, x.cp = some c → c ≠ S1.runs.length ∧ Live.Quiet D c) → ∀ (A B : Bool),
      let R : UState F × Nat := if A = true then (MotionU.startRun C D S1.runs.length, S1.runs.length)
        else if B = true then
          ((if (C.cfg c).tick then D.addLog el (.tick 0) else D).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (D, S1.runs.length)
      Hn R.1 := by
    intro D h3 hD A B
    dsimp only
    split
    · exact h3.startRun hD
    · split
      · have h4 : Hn (if (C.cfg c).tick = true then D.addLog el (.tick 0) else D) := by split <;> exact h3.eq
        exact h4.setRun _ _ (fun _ => rfl) (fun _ _ _ _ _ hf => hf)
      · exact h3
  exact key _ h3 hD _ _

/-- The run that RunTransition returns. -/
theorem runTransition_snd (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) :
    (runTransition C S el m c d intro cp pend).2 = S.runs.length := by
  have e : (if d = true then S.addLog el (.deferred intro) else S).runs = S.runs := by split <;> rfl
  unfold MotionU.runTransition
  simp only [e]
  split
  · rfl
  · split <;> rfl

/-- The last run, which RunTransition adds. -/
theorem rt_last (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) :
    S.runs.length < (runTransition C S el m c d intro cp pend).1.runs.length ∧
    ∀ z, (runTransition C S el m c d intro cp pend).1.runs[S.runs.length]? = some z → z.pend = pend := by
  have a := (Adds.runTransition C S el m c d intro cp pend).runs
  have l := congrArg List.length a
  simp only [sigs, List.length_map, List.length_append, List.length_cons, List.length_nil] at l
  refine ⟨by omega, fun z hz => ?_⟩
  have := congrArg (fun l => l[S.runs.length]?) a
  simp [sigs, hz, sig] at this
  exact this.2.2.2

theorem Hn.getConfig {S : UState F} (h : Hn S) (m : Nat) : Hn (getConfig C S m).1 ∧ (getConfig C S m).1.runs = S.runs ∧
    (getConfig C S m).1.pends = S.pends ∧ ∀ (i : Nat) (y : UMgr), (getConfig C S m).1.mgrs[i]? = some y → ∃ z : UMgr, S.mgrs[i]? = some z ∧ y.outroRun = z.outroRun := by
  unfold MotionU.getConfig
  split
  · exact ⟨h, rfl, rfl, fun i y hy => ⟨y, hy, rfl⟩⟩
  · split
    · exact ⟨h, rfl, rfl, fun i y hy => ⟨y, hy, rfl⟩⟩
    · simp only
      split
      · exact ⟨h.eq, rfl, rfl, fun i y hy => ⟨y, hy, rfl⟩⟩
      · refine ⟨Hn.setMgr (h.eq (S' := S.addLog _ _)) m _ (fun y _ r hr => Or.inl hr), rfl, rfl, fun i y hy => ?_⟩
        exact OroSame.setMgr _ m _ (by intro _; rfl) i y hy

/-- TransitionIn of a manager whose [[OutroRun]] is no outstanding outro. -/
theorem Hn.transitionIn {S : UState F} (h : Hn S) (m : Nat) (hq : ∀ y r, S.mgrs[m]? = some y → y.outroRun = some r → r < S.runs.length ∧ Live.Quiet S r) :
    Hn (transitionIn C S m) := by
  unfold MotionU.transitionIn
  split
  · exact h
  · split
    · exact h
    · rename_i x hx
      have hx : S.mgrs[m]? = some x := hx
      have h1 : Hn ({ S with inert := S.inert.filter (· != x.el) } : UState F) := h.eq
      have qo : ∀ r, x.outroRun = some r → Live.Quiet ({ S with inert := S.inert.filter (· != x.el) } : UState F) r :=
        fun r hr => (hq x r hx hr).2.of_eq' rfl rfl
      simp only
      split
      · split
        · rename_i r hr
          have h2 := h1.abort (qo r hr)
          split
          · split
            · exact h2.eq
            · exact h2
          · exact h2
        · exact h1
      · -- the state before the configuration is read
        have h2 : Hn (if (!x.dir.isOut) = true then MotionU.abortOpt ({ S with inert := S.inert.filter (· != x.el) } : UState F) x.introRun
            else { S with inert := S.inert.filter (· != x.el) }) ∧
            (if (!x.dir.isOut) = true then MotionU.abortOpt ({ S with inert := S.inert.filter (· != x.el) } : UState F) x.introRun
            else { S with inert := S.inert.filter (· != x.el) }).runs.length = S.runs.length ∧
            (if (!x.dir.isOut) = true then MotionU.abortOpt ({ S with inert := S.inert.filter (· != x.el) } : UState F) x.introRun
            else { S with inert := S.inert.filter (· != x.el) }).mgrs = S.mgrs ∧
            (∀ r, x.outroRun = some r → Live.Quiet (if (!x.dir.isOut) = true then MotionU.abortOpt ({ S with inert := S.inert.filter (· != x.el) } : UState F) x.introRun
            else { S with inert := S.inert.filter (· != x.el) }) r) := by
          split
          · refine ⟨h1.abortOpt (h1.2.quiet hx), by rw [abortOpt_len], by cases x.introRun <;> rfl, fun r hr y hy q hl => ?_⟩
            cases hi : x.introRun with
            | none => rw [hi] at hy hl; exact qo r hr y hy q hl
            | some i =>
              rw [hi] at hy hl
              obtain ⟨z, hz, e | ⟨-, e⟩⟩ := setRun_get _ i _ r y hy
              · subst e; exact qo r hr y hz q hl
              · rw [e]; simp [outb]
          · exact ⟨h1, rfl, rfl, qo⟩
        generalize (if (!x.dir.isOut) = true then MotionU.abortOpt ({ S with inert := S.inert.filter (· != x.el) } : UState F) x.introRun
            else { S with inert := S.inert.filter (· != x.el) }) = S2 at h2 ⊢
        obtain ⟨h2, l2, m2, q2⟩ := h2
        obtain ⟨h3, r3, p3, o3⟩ := h2.getConfig (C := C) m
        generalize MotionU.getConfig C S2 m = R at h3 r3 p3 o3 ⊢
        obtain ⟨S3, res⟩ := R
        cases res with
        | none => exact h3.eq
        | some cd =>
          obtain ⟨c, d⟩ := cd
          simp only at h3 r3 p3 o3 ⊢
          have hcp : ∀ q, (match S3.mgr? m with
              | some y => y.outroRun
              | none => none) = some q → q < S3.runs.length ∧ Live.Quiet S3 q := by
            intro q hq3
            cases hy : S3.mgr? m with
            | none => rw [hy] at hq3; cases hq3
            | some y =>
              rw [hy] at hq3
              obtain ⟨z, hz, e⟩ := o3 m y hy
              rw [m2, hx] at hz; cases hz
              have hq3 : x.outroRun = some q := by rw [← e]; exact hq3
              exact ⟨by rw [r3, l2]; exact (hq x q hx hq3).1, (q2 q hq3).of_eq' r3 p3⟩
          have h4 := h3.runTransition (C := C) x.el (some m) c d true _ none hcp
          refine h4.setMgr m _ (fun y _ r hr => Or.inr ?_)
          have hr : (MotionU.runTransition C S3 x.el (some m) c d true _ none).2 = r := Option.some.inj hr
          rw [runTransition_snd] at hr
          subst hr
          exact rt_last (C := C) S3 x.el (some m) c d true _ none

/-- TransitionOut, which reports to any removal. -/
theorem Hn.transitionOut {S : UState F} (h : Hn S) (m p : Nat) : Hn (transitionOut C S m p) := by
  unfold MotionU.transitionOut
  split
  · exact h
  · split
    · exact h
    · rename_i x hx
      simp only
      split
      · exact (h.decr p).setMgr m _ (fun _ _ _ hr => Or.inl hr)
      · have h1 : Hn (if (!x.dir.isIn && x.cfg.isSome) = true then
            ({ S with inert := x.el :: S.inert.filter (· != x.el), reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
            else { S with inert := x.el :: S.inert.filter (· != x.el) }) := by split <;> exact h.eq
        generalize (if (!x.dir.isIn && x.cfg.isSome) = true then
            ({ S with inert := x.el :: S.inert.filter (· != x.el), reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
            else { S with inert := x.el :: S.inert.filter (· != x.el) }) = S1 at h1 ⊢
        obtain ⟨h3, -⟩ := h1.getConfig (C := C) m
        generalize MotionU.getConfig C S1 m = R at h3 ⊢
        obtain ⟨S3, res⟩ := R
        cases res with
        | none => exact h3.eq
        | some cd =>
          obtain ⟨c, d⟩ := cd
          simp only at h3 ⊢
          have hcp : ∀ q, (match S3.mgr? m with
              | some y => y.introRun
              | none => none) = some q → q < S3.runs.length ∧ Live.Quiet S3 q := by
            intro q hq
            cases hy : S3.mgr? m with
            | none => rw [hy] at hq; cases hq
            | some y => rw [hy] at hq; exact ⟨(h3.2 m y q hy hq).1, h3.2.quiet hy q hq⟩
          exact (h3.runTransition (C := C) x.el (some m) c d false _ (some p) hcp).setMgr m _ (fun _ _ _ hr => Or.inl hr)

theorem Hn.outs (p : Nat) : ∀ (ms : List Nat) (S : UState F), Hn S → Hn (ms.foldl (fun S m => MotionU.transitionOut C S m p) S)
  | [], _, h => h
  | m :: ms, _, h => Hn.outs p ms _ (h.transitionOut m p)

/-- The scheduled intros of managers that no unit that is being removed encloses. -/
theorem Hn.intros {T : List (Nat × Option Nat)} : ∀ (ms : List Nat) (S : UState F), Inv S T → S.failed = false → NoThrow C → (∀ m ∈ ms, (m, none) ∈ T) →
    Hn S → Hn (intros C S ms)
  | [], _, _, _, _, _, h => h
  | m :: ms, S, I, hf, hC, hm, h => by
    have q : ∀ y r, S.mgrs[m]? = some y → y.outroRun = some r → Live.Quiet S r :=
      fun y r hy hr => (I.acc hf).quiet (hm m (by simp)) (fun q e => by cases e) y r hy hr
    exact Hn.intros ms _ (inv_transitionIn C I m (fun _ => q)) ((Adds.transitionIn hC S hf m).fl.trans hf) hC (fun i hi => hm i (by simp [hi]))
      (h.transitionIn m (fun y r hy hr => ⟨I.st.oi m y r hy hr, q y r hy hr⟩))

theorem inv_cancel {S : UState F} {E : List (Nat × Option Nat)} {p : Nat} {kids : List INode} (I : Inv S (E ++ liftC (some p) (ownL kids))) :
    Inv (S.setPend p (fun x => { x with live := false })) (E ++ ownL kids) := by
  have I0 := I.of_dstep (DStep.cancel I.st.good p)
  have hp0 : liveb (S.setPend p (fun x => { x with live := false })) p = false := by
    simp only [liveb, UState.setPend, List.getElem?_modify, ite_true]
    cases S.pends[p]? <;> rfl
  refine ⟨I0.st, fun hf => ?_⟩
  have a := I0.acc hf
  refine ⟨a.lb, ?_, ?_, ?_⟩
  · intro m y r x q hy hr hx ho hq
    have := a.own m y r x q hy hr hx ho hq
    simp only [List.mem_append] at this ⊢
    rcases this with h | h
    · exact Or.inl h
    · rcases mem_liftC h with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact Or.inr h1
      · cases h1; rw [hp0] at hq; cases hq
  · have := a.nd; rw [List.map_append, liftC_fst, ← List.map_append] at this; exact this
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact a.bd e (List.mem_append_left _ he)
    · obtain ⟨c, hc⟩ : ∃ c, (e.1, c) ∈ liftC (some p) (ownL kids) := by
        simp only [liftC, List.mem_map]; exact ⟨_, ⟨e, he, rfl⟩⟩
      exact a.bd (e.1, c) (List.mem_append_right _ hc)

/-- A unit that is selected again: its removal is cancelled, so its outros no longer report to a live removal. -/
theorem Hn.resume (hC : NoThrow C) {S : UState F} (h : Hn S) {E : List (Nat × Option Nat)} {k : Val} {p : Nat} {g : Option Nat} {kids : List INode}
    (I : Inv S (E ++ ownU [.mk k (.leaving p) g kids])) (hf : S.failed = false) : Hn (resumeUnit C S (.mk k (.leaving p) g kids)).1 := by
  let S1 : UState F := S.setPend p (fun x => { x with live := false })
  have e : (resumeUnit C S (.mk k (.leaving p) g kids)).1 = MotionU.intros C S1 (tOfL S1 true kids) := rfl
  have d := DStep.cancel I.st.good p
  have h1 : Hn S1 := ⟨fun r x q hx hp hl => h.1 r x q hx hp (d.lv q hl), h.2⟩
  rw [ownU_one, stOwner] at I
  have I1 := inv_cancel I
  rw [e]
  exact Hn.intros _ S1 I1 hf hC (fun m hm => List.mem_append_right _ (tOfL_own S1 true kids m hm)) h1

/-! ## The destruction of finished units -/

theorem countP_same {p : URun F → Bool} : ∀ (l l' : List (URun F)), l'.length = l.length → (∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → p y = true → p x = true) →
    l'.countP p = l.countP p → ∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → p x = true → p y = true
  | [], _, _, _, _, i, x, y, hx, _, _ => by simp at hx
  | a :: l, [], hl, _, _, _, _, _, _, _, _ => by simp at hl
  | a :: l, b :: l', hl, hm, hc, i, x, y, hx, hy, hp => by
    have hm' : ∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → p y = true → p x = true := fun i x y h1 h2 => hm (i + 1) x y (by simpa using h1) (by simpa using h2)
    have hl' : l'.length = l.length := by simpa using hl
    have le : l'.countP p ≤ l.countP p := by
      clear hc hm hx hy hp hl
      induction l generalizing l' with
      | nil => simp at hl'; subst hl'; simp
      | cons c l ih =>
        cases l' with
        | nil => simp at hl'
        | cons d l' =>
          have := ih l' (fun i x y h1 h2 => hm' (i + 1) x y (by simpa using h1) (by simpa using h2)) (by simpa using hl')
          have h0 := hm' 0 c d rfl rfl
          simp only [List.countP_cons]
          split <;> split <;> simp_all <;> omega
    have h0 := hm 0 a b rfl rfl
    simp only [List.countP_cons] at hc
    have hab : p a = true → p b = true := by
      intro ha
      cases hb : p b with
      | true => rfl
      | false => simp [ha, hb] at hc; omega
    have hc' : l'.countP p = l.countP p := by
      split at hc <;> split at hc <;> simp_all <;> omega
    cases i with
    | zero => simp at hx hy; subst hx; subst hy; exact hab hp
    | succ i => exact countP_same l l' hl' hm' hc' i x y (by simpa using hx) (by simpa using hy) hp

/-- The destruction of units whose removals are done: it stops no outstanding outro (`DStep` keeps the counts of the live removals). -/
theorem Hn.destroy {S S' : UState F} (h : Hn S) (d : DStep S S') (hf : S.failed = false) (hl : S'.runs.length = S.runs.length) : Hn S' := by
  refine ⟨fun r y q hy hp hlv => ?_, .of_good d.w.good⟩
  have hr : r < S.runs.length := by
    rw [← hl]
    rcases Nat.lt_or_ge r S'.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  obtain ⟨x, hx⟩ : ∃ x, S.runs[r]? = some x := ⟨_, List.getElem?_eq_getElem hr⟩
  obtain ⟨y', hy', mx⟩ := d.w.rmono.2 r x hx
  rw [hy] at hy'; cases hy'
  have hp' : x.pend = some q := by rw [← mx.pend]; exact hp
  have hlv' := d.lv q hlv
  rcases h.1 r x q hx hp' hlv' with hx' | ⟨a, b⟩
  · exact Or.inl (mx.fin hx')
  · cases e : x.phase.isFin with
    | true => exact Or.inl (mx.fin e)
    | false =>
      have ho : outb q x = true := by simp [outb, hp', a, b, e]
      have hc : cnt S' q = cnt S q := by
        have := ((d.s hf).bal q hlv).2
        rw [d.rl] at this; omega
      have := countP_same S.runs S'.runs hl (fun i x y hx hy hp => by
        obtain ⟨y', hy', mx⟩ := d.w.rmono.2 i x hx
        rw [hy] at hy'; cases hy'
        exact outb_mon mx q hp) hc r x y hx hy ho
      simp only [outb, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact Or.inr ⟨this.1.1.2, this.1.2⟩

theorem len_destroyEl (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) : (destroyEl S v iid ms).runs.length = S.runs.length := by
  rw [destroyEl_eq]
  have h1 : ∀ (ms : List Nat) (S : UState F), (ms.foldl (fun S m =>
      (match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S).setMgr m (fun x => { x with alive := false })) S).runs.length = S.runs.length := by
    intro ms
    induction ms with
    | nil => exact fun S => rfl
    | cons m ms ih =>
      intro S
      rw [List.foldl_cons, ih]
      show (match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S).runs.length = _
      split
      · rw [abortOpt_len, abortOpt_len]
      · rfl
  have h1 := h1 ms S
  dsimp only at h1 ⊢
  generalize (ms.foldl _ S) = S1 at h1 ⊢
  rw [← h1]
  unfold dRec dTd dAnim
  dsimp only
  split <;> split <;> simp [UState.addLog, MotionU.abortRun, UState.setRun]

mutual
theorem len_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), (destroyL S v ns).runs.length = S.runs.length
  | [], S => by simp only [destroyL]
  | .el iid ms kids :: rest, S => by simp only [destroyL]; rw [len_destroyL v rest, len_destroyL v kids, len_destroyEl]
  | .slot sc us :: rest, S => by simp only [destroyL]; rw [len_destroyL v rest, len_destroyU v us]
theorem len_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), (destroyU S v us).runs.length = S.runs.length
  | [], S => by simp only [destroyU]
  | .mk k st g kids :: rest, S => by
    cases st <;> (simp only [destroyU]; rw [len_destroyU v rest, len_destroyL v kids]) <;> rfl
end

mutual
theorem len_sweepL : ∀ (ns : List INode) (S : UState F), (sweepL S ns).1.runs.length = S.runs.length
  | [], S => by simp only [sweepL]
  | .el iid ms kids :: rest, S => by simp only [sweepL]; rw [len_sweepL rest, len_sweepL kids]
  | .slot sc us :: rest, S => by simp only [sweepL]; rw [len_sweepL rest, len_sweepU us us]
theorem len_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), (sweepU S all us).1.runs.length = S.runs.length
  | [], S => by simp only [sweepU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]; split
    · rw [len_sweepU all rest, len_destroyL]
    · simp only; rw [len_sweepU all rest, len_sweepL kids]
end

/-! ## The steps of a page -/

theorem Hn.sweep {S : UState F} (h : Hn S) (I : TInv S) (hf : S.failed = false) : Hn (sweep S) :=
  h.destroy (tinv_sweep I).2 hf (len_sweepL S.tree S)

theorem Hn.settle (T : F) : ∀ (fuel : Nat) (S : UState F), Hn S → TInv S → Dead S → S.failed = false → Hn (settle C S T fuel)
  | 0, S, h, _, _, _ => by simp only [MotionU.settle]; exact h
  | fuel + 1, S, h, I, hd, hf => by
    simp only [MotionU.settle]
    split
    · exact h
    · rename_i r d hn
      obtain ⟨x, hx, ha, hfin⟩ := nextDue_spec S T hn
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have h1 : Hn S1 := by rw [← hS1]; exact h.eq
      have I1 : TInv S1 := by
        have I0 : Inv S (ownL S.tree) := I
        rw [← hS1]; exact I0.of_eq rfl rfl rfl rfl rfl
      have hd1 : Dead S1 := fun e => by rw [← hS1] at e; rw [show S.failed = true from e] at hf; cases hf
      have f1 : S1.failed = false := by rw [← hS1]; exact hf
      have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
      have key : Hn (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => MotionU.startRun C S1 r
            | _ => MotionU.finishRun C S1 r
          | none => S1) ∧ TInv (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => MotionU.startRun C S1 r
            | _ => MotionU.finishRun C S1 r
          | none => S1) ∧ Dead (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => MotionU.startRun C S1 r
            | _ => MotionU.finishRun C S1 r
          | none => S1) ∧ (match S1.run? r with
          | some x => match x.phase with
            | .wait _ => MotionU.startRun C S1 r
            | _ => MotionU.finishRun C S1 r
          | none => S1).failed = false := by
        simp only [UState.run?, hx1]
        split
        · obtain ⟨a, b⟩ := tinv_start (C := C) I1 hd1 hx1 ha hfin
          exact ⟨h1.startRun (fun y hy => by rw [hx1] at hy; cases hy; exact ⟨hfin, hcp_of I1.st hx1⟩), a, b, (Adds.startRun C S1 r).fl.trans f1⟩
        · obtain ⟨a, b⟩ := tinv_finish (C := C) I1 hd1 hx1 ha hfin
          exact ⟨h1.finishRun r, a, b, (Adds.finishRun C S1 r).fl.trans f1⟩
      obtain ⟨k1, k2, k3, k4⟩ := key
      obtain ⟨I3, d3⟩ := tinv_sweep k2
      exact Hn.settle T fuel _ (k1.sweep k2 k4) I3 (k3.of_dstep d3) (d3.w.fl.trans k4)

theorem Hn.finish {S : UState F} (h : Hn S) (I : TInv S) (hf : S.failed = false) : Hn (finish C S) := by
  unfold MotionU.finish MotionU.failCheck
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨I2, d2⟩ := tinv_sweep I
  exact Hn.settle _ _ _ (h.sweep I hf) I2 (Dead.of_dstep d2 (fun e => by rw [hf] at e; cases e)) (d2.w.fl.trans hf)

theorem Hn.frame {S : UState F} (h : Hn S) (d : Doc S) (T : F) : Hn (frame C S T) := by
  have h1 := Hn.settle (C := C) T (fuelOf S) S h d.inv.1 d.inv.2 d.fl
  unfold MotionU.frame
  obtain ⟨a, b, c, -⟩ := frame_tail C T (List.range (MotionU.settle C S T (fuelOf S)).runs.length) { MotionU.settle C S T (fuelOf S) with now := T }
  exact h1.eq a c b

/-- An update of the blocks keeps `Hn`. -/
theorem threadHn (hC : NoThrow C) : Thread C (fun _ => True) (fun S l => Inv S l ∧ Hn S ∧ S.failed = false) ownL (fun u => ownU [u]) where
  perm := fun h p => ⟨threadInv (C := C).perm h.1 p, h.2⟩
  nil := threadInv (C := C).nil
  el := threadInv (C := C).el
  slot := threadInv (C := C).slot
  onn := threadInv (C := C).onn
  ong := threadInv (C := C).ong
  pause := fun S E k g kids h => by
    refine ⟨threadInv.pause S E k g kids h.1, ?_, (pause_adds hC S h.2.2 none k .on g kids).2.1.fl h.2.2⟩
    rw [MotionU.Live.pauseUnit_fst]
    refine Hn.outs _ _ _ ⟨fun r x q hx hp hl => h.2.1.1 r x q hx hp ?_, h.2.1.2⟩
    have hq := h.1.st.good.pl r x q hx hp
    simp only [liveb] at hl ⊢
    rw [List.getElem?_append_left hq] at hl; exact hl
  resume := fun S E k p g kids h => by
    refine ⟨threadInv.resume S E k p g kids h.1, ?_, (resume_adds hC S h.2.2 (.mk k (.leaving p) g kids)).1.fl h.2.2⟩
    exact h.2.1.resume hC h.1 h.2.2
  newE := fun S E id path td ht h => ⟨threadInv (C := C).newE S E id path td ht h.1, h.2.1.eq, h.2.2⟩
  newM := fun S E id td dirs inn ht h => by
    refine ⟨threadInv (C := C).newM S E id td dirs inn ht h.1, ⟨h.2.1.1, fun m y r hy hr => ?_⟩, h.2.2⟩
    simp only [newMgrs, newEl] at hy ⊢
    rcases Nat.lt_or_ge m S.mgrs.length with hm | hm
    · rw [List.getElem?_append_left hm] at hy; exact h.2.1.2 m y r hy hr
    · rw [List.getElem?_append_right hm] at hy
      have := List.mem_of_getElem? hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp this
      cases hr
  intros := fun S E ns ms hm h => ⟨threadInv.intros S E ns ms hm h.1,
    Hn.intros ms S h.1 h.2.2 hC (fun m hm' => List.mem_append_right _ (hm m hm')) h.2.1, (Adds.intros hC ms S h.2.2).fl.trans h.2.2⟩

theorem Hn.flush (hC : NoThrow C) {t} {S : UState F} (h : Hn S) (f : Fit t S) (ws : List (Nat × Val)) : Hn (flushC C t S ws) := by
  obtain ⟨u1, -, -⟩ := updated_ok hC f ws
  rw [flushC_eq f.doc.fl]
  refine Hn.finish ?_ u1.inv u1.fl
  have := (threadHn hC).upd t S.tree (begun S ws) [] [] (idsIn_true t) ⟨by
    have := f.doc.inv.1; unfold TInv at this; exact this.of_eq rfl rfl rfl rfl rfl, h.eq, f.doc.fl⟩
  exact this.2.1.eq

theorem Hn.mount (hC : NoThrow C) (t : List CNode) (env : List (Nat × Val)) (intro : Bool) : Hn (mountC C t env intro) := by
  obtain ⟨a, -⟩ := mounting_ok hC t env intro
  rw [mountC_eq]
  refine Hn.finish ?_ a.inv a.fl
  obtain ⟨b, c⟩ := (threadHn hC).inst t (start0 env intro) none [] [] (idsIn_true t) ⟨Inv.empty rfl rfl rfl rfl,
    ⟨fun r x q hx => by simp [start0] at hx, fun m y r hy => by simp [start0] at hy⟩, rfl⟩
  unfold mounting
  dsimp only
  simp only [List.nil_append] at b
  exact Hn.intros _ _ (b.1.of_eq (S' := { (instC (start0 env intro : UState F) none [] t).1 with tree := (instC (start0 env intro : UState F) none [] t).2.1, ie := true })
    rfl rfl rfl rfl rfl) b.2.2 hC c b.2.1.eq

end SvelteRender.Pkg15Components10
