/-
  Annex D (SvelteStdlib, area "full"): the theorems on `svelte/reactivity/window`
  (SvelteStdlib/FullWindow.lean). They hold for every state reached from a new export, and
  connect the listener (held between start and stop, `listening`) to [[Count]] through
  `Subscriber.held_iff_active`.
-/
import SvelteStdlib.FullWindow

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullWindow

open Subscriber

variable {W : Type} [DecidableEq W]

theorem run_append (σ : CS) (a b : List SOp) : run σ (a ++ b) = run (run σ a) b := by
  induction a generalizing σ with
  | nil => rfl
  | cons o a ih => exact ih (step σ o)

/-- A createSubscriber state reached from the initial state. -/
def Reach (cs : CS) : Prop := ∃ s, cs = run CS.init s

theorem Reach.step {cs : CS} (h : Reach cs) (o : SOp) : Reach (step cs o) := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s ++ [o], by rw [run_append]; rfl⟩

/-- In a reachable state the listener is held exactly while [[Count]] is positive
    (`held_iff_active`). -/
theorem listening_iff {cs : CS} (h : Reach cs) : listening cs ↔ 0 < cs.count := by
  obtain ⟨s, rfl⟩ := h
  have := (held_iff_active s).1
  unfold listening
  rw [this]
  split <;> simp_all

/-! ### Event-driven values -/

theorem wstep_reach (σ : EV W) (o : WOp W) (h : Reach σ.cs) : Reach (wstep σ o).cs := by
  cases o with
  | read t => exact h.step _
  | teardown => exact h.step SOp.teardown
  | flush => exact h.step SOp.flush
  | event τ =>
    show Reach (dispatch σ τ).cs
    unfold dispatch; split
    · exact h.step SOp.update
    · exact h
  | host v => exact h

theorem wrun_props (σ : EV W) (ops : List (WOp W)) (h : Reach σ.cs) :
    Reach (wrun σ ops).cs ∧ (wrun σ ops).events = σ.events ∧ (wrun σ ops).browser = σ.browser ∧
      (wrun σ ops).value = lastHost σ.value ops := by
  induction ops generalizing σ with
  | nil => exact ⟨h, rfl, rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (wstep σ o) (wstep_reach σ o h)
    have he : (wstep σ o).events = σ.events ∧ (wstep σ o).browser = σ.browser := by
      cases o <;> simp only [wstep, readCurrent, dispatch, hostSet] <;> (try split) <;> simp
    refine ⟨h1, h2.trans he.1, h3.trans he.2, ?_⟩
    rw [wrun, h4]
    cases o <;> simp only [wstep, readCurrent, dispatch, hostSet, lastHost] <;> (try split) <;> rfl

/-- lib.window.resize, lib.window.scroll, lib.window.online (sec-createreactivevalue,
    sec-createsubscriber-function): in every state reached from a new export by reads, effect
    destructions, flushes, events and changes of the property, an event of type τ notifies the
    reactions that read `current` (a new version of [[VersionSource]]) exactly when some reaction
    depends on `current` ([[Count]] is positive, so the listener of start is held) and τ is one
    of the export's event types. In particular an event of another type never notifies (the
    second sentence of lib.window.resize), and no event notifies once no reaction depends on it
    (the listener has been removed, the second sentence of lib.window.scroll). -/
theorem event_notifies (v : W) (b : Bool) (evs : List String) (ops : List (WOp W)) (τ : String) :
    (wstep (wrun (winit v b evs) ops) (.event τ)).cs.ver ≠ (wrun (winit v b evs) ops).cs.ver ↔
      0 < (wrun (winit v b evs) ops).cs.count ∧ τ ∈ evs := by
  obtain ⟨hr, he, _, _⟩ := wrun_props (winit v b evs) ops ⟨[], rfl⟩
  have hl := listening_iff hr
  have he' : (wrun (winit v b evs) ops).events = evs := he
  simp only [wstep, dispatch, he']
  split
  · rename_i h
    simp only [step]
    exact ⟨fun _ => ⟨hl.mp h.1, h.2⟩, fun _ => by omega⟩
  · rename_i h
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro h'; exact h ⟨hl.mpr h'.1, h'.2⟩

/-- lib.window.value (the value is not cached): after any operations, `current` returns, in a
    browser, the value the host last gave the property, whether or not an event announced the
    change and whether or not the read is in a reaction; outside a browser it returns undefined
    (lib.window.server). -/
theorem read_live (v : W) (b : Bool) (evs : List String) (ops : List (WOp W)) (t : Bool) :
    (readCurrent (wrun (winit v b evs) ops) t).1 = if b then some (lastHost v ops) else none := by
  obtain ⟨_, _, hb, hv⟩ := wrun_props (winit v b evs) ops ⟨[], rfl⟩
  have hb' : (wrun (winit v b evs) ops).browser = b := hb
  have hv' : (wrun (winit v b evs) ops).value = lastHost v ops := hv
  simp only [readCurrent]; rw [hb', hv']

def notHost : WOp W → Bool
  | .host _ => false
  | _ => true

/-- The changes of the property by the host never notify a reaction: the createSubscriber state
    after any operations is the one after the same operations without the changes of the
    property. Only events (and stops) give new versions. -/
theorem host_silent (σ : EV W) (ops : List (WOp W)) :
    (wrun σ ops).cs = (wrun σ (ops.filter notHost)).cs := by
  suffices ∀ σ σ' : EV W, σ.cs = σ'.cs → σ.events = σ'.events →
      (wrun σ ops).cs = (wrun σ' (ops.filter notHost)).cs from this σ σ rfl rfl
  induction ops with
  | nil => intro σ σ' h _; exact h
  | cons o os ih =>
    intro σ σ' hc he
    rcases σ with ⟨c, v1, b1, e1⟩
    rcases σ' with ⟨c', v2, b2, e2⟩
    simp only at hc he
    subst hc; subst he
    cases o with
    | host w => exact ih _ _ rfl rfl
    | read t =>
      apply ih <;> rfl
    | teardown => apply ih <;> rfl
    | flush => apply ih <;> rfl
    | event τ =>
      apply ih <;> simp only [wstep, dispatch] <;> split <;> rfl

/-- lib.window.server: when no read of `current` happens in a tracking context (on the server no
    reaction runs, so every read is outside one), start is never called, so no listener is added,
    and no operation changes the createSubscriber state. -/
theorem server_no_listener (v : W) (b : Bool) (evs : List String) (ops : List (WOp W))
    (hu : ∀ o ∈ ops, ∀ t, o = .read t → t = false) :
    (wrun (winit v b evs) ops).cs = CS.init := by
  suffices ∀ σ : EV W, σ.cs = CS.init → (wrun σ ops).cs = CS.init from this _ rfl
  induction ops with
  | nil => intro σ h; exact h
  | cons o os ih =>
    intro σ h
    apply ih (fun o' ho t ht => hu o' (List.mem_cons_of_mem _ ho) t ht)
    cases o with
    | read t =>
      have := hu _ (List.mem_cons_self) t rfl
      subst this; simp [wstep, readCurrent, h, step]
    | teardown => simp [wstep, h, step, CS.init]
    | flush => simp [wstep, h, step, CS.init]
    | event τ =>
      have : ¬ listening CS.init := by simp [listening, held, CS.init]
      simp [wstep, dispatch, this, h]
    | host w => simpa [wstep, hostSet] using h

/-! ### Polled values -/

theorem pstep_reach (σ : PV W) (o : POp W) (h : Reach σ.cs) : Reach (pstep σ o).cs := by
  cases o with
  | read t => exact h.step _
  | teardown => exact h.step SOp.teardown
  | flush => exact h.step SOp.flush
  | frame =>
    show Reach (pframe σ).cs
    unfold pframe; split
    · exact h.step SOp.update
    · exact h
  | host v => exact h

theorem prun_reach (σ : PV W) (ops : List (POp W)) (h : Reach σ.cs) : Reach (prun σ ops).cs := by
  induction ops generalizing σ with
  | nil => exact h
  | cons o os ih => exact ih _ (pstep_reach σ o h)

/-- lib.window.screen: in every state reached from a new `screenLeft` or `screenTop`, an animation
    frame notifies the reactions that read `current` exactly when some reaction depends on it and
    the property differs from the value recorded at the previous frame (or when polling started),
    and then records the new value; when no reaction depends on it, a frame does nothing (polling
    has stopped). -/
theorem frame_notifies (v : W) (ops : List (POp W)) :
    let σ := prun (pinit v) ops
    ((pframe σ).cs.ver ≠ σ.cs.ver ↔ 0 < σ.cs.count ∧ σ.value ≠ σ.last) ∧
      (0 < σ.cs.count → (pframe σ).last = σ.value) ∧ (σ.cs.count = 0 → pframe σ = σ) := by
  intro σ
  have hl := listening_iff (prun_reach (pinit v) ops ⟨[], rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · unfold pframe
    split
    · rename_i h
      simp only [step]
      exact ⟨fun _ => ⟨hl.mp h.1, h.2⟩, fun _ => by omega⟩
    · rename_i h
      simp only [ne_eq, not_true_eq_false, false_iff]
      intro h'; exact h ⟨hl.mpr h'.1, h'.2⟩
  · intro hc
    unfold pframe
    split
    · rfl
    · rename_i h'
      by_cases h : σ.value = σ.last
      · exact h.symm
      · exact absurd ⟨hl.mpr hc, h⟩ h'
  · intro hc
    unfold pframe
    split
    · rename_i h; exact absurd hc (Nat.pos_iff_ne_zero.mp (hl.mp h.1))
    · rfl

/-! ### devicePixelRatio -/

/-- The ratio after a sequence of changes of the host's ratio. -/
def lastRatio (d : W) : List W → W
  | [] => d
  | e :: es => lastRatio e es

/-- lib.window.dpr: after any sequence of changes of the host's ratio, each delivered as the
    `change` event of the watched media query list when its match state changes, [[Source]] holds
    the current ratio, the query for the current ratio is watched, and the source has had one
    new version for each change of the ratio (so the reactions that read `current` re-run once
    per change, and not when the ratio is set to the value it already has). -/
theorem dpr_follows (d0 : W) (ds : List W) :
    (dprRun (dprInit d0) ds).val = lastRatio d0 ds ∧ (dprRun (dprInit d0) ds).watched = lastRatio d0 ds ∧
      (dprRun (dprInit d0) ds).dpr = lastRatio d0 ds ∧ (dprRun (dprInit d0) ds).ver = changes d0 ds := by
  suffices ∀ σ : DPR W, σ.val = σ.dpr → σ.watched = σ.dpr →
      (dprRun σ ds).val = lastRatio σ.dpr ds ∧ (dprRun σ ds).watched = lastRatio σ.dpr ds ∧
        (dprRun σ ds).dpr = lastRatio σ.dpr ds ∧ (dprRun σ ds).ver = σ.ver + changes σ.dpr ds by
    simpa [dprInit] using this (dprInit d0) rfl rfl
  induction ds with
  | nil => intro σ h1 h2; exact ⟨h1, h2, rfl, rfl⟩
  | cons d ds ih =>
    intro σ h1 h2
    by_cases hd : σ.dpr = d
    · have hs : dprRatio σ d = { σ with dpr := d } := by
        simp [dprRatio, hd]
      obtain ⟨a, b, c, e⟩ := ih { σ with dpr := d } (by simp [h1, hd]) (by simp [h2, hd])
      simp only [dprRun, hs, lastRatio, changes, hd, ite_true] at a b c e ⊢
      exact ⟨a, b, c, by omega⟩
    · have hs : dprRatio σ d = { σ with val := d, ver := σ.ver + 1, watched := d, dpr := d } := by
        have hw : σ.dpr = σ.watched := h2.symm
        have hd' : ¬ d = σ.watched := by rw [← hw]; exact Ne.symm hd
        have hd'' : ¬ σ.val = d := by rw [h1]; exact hd
        have hw' : ¬ σ.watched = d := by rw [← hw]; exact hd
        simp [dprRatio, dprChange, hw, hd', hd'', hw', hd]
      obtain ⟨a, b, c, e⟩ := ih { σ with val := d, ver := σ.ver + 1, watched := d, dpr := d } rfl rfl
      simp only [dprRun, hs, lastRatio, changes, hd, ite_false] at a b c e ⊢
      exact ⟨a, b, c, by omega⟩

end FullWindow
end SvelteStdlib
