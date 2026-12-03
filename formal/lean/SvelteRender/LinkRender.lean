/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine and in `render`
  (sec-annex-d-render-link): the events of the instance tree that the machine runs (callbacks after
  a mount or a step, teardowns at `unmount`) are those of instances whose content `render` puts in
  the DOM for the current keys.

  * `machine_render_mount`: after `mount` and `flushSync()` on the machine (`machine_mount`), every
    callback that the machine runs is that of an instance whose marker is in the DOM that `render`
    gives for the same keys;
  * `machine_render_step`: in every state of a run of the instance tree, every callback that a step
    to the keys `σ'` runs is one that the machine runs for the tree of `σ'` (`step_runs_machine`)
    and belongs to an instance whose marker is in the DOM that `render` gives for `σ'`;
  * `machine_render_unmount`: every teardown that `unmount` runs on the machine
    (`machine_unmount`) belongs to an instance whose marker is in the DOM that `render` gave for the
    keys of the mount (the DOM that `unmount` removes).

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachineMain
import SvelteRender.IntegRender

namespace SvelteRender.Link

open SvelteCore SvelteRender.Comp SvelteRender.Integ
open SvelteReactivity (St Event)

set_option linter.unusedSectionVars false

variable {K W V : Type} {M : Type} [Inhabited M] [DecidableEq M] [DecidableEq K]
variable {caller : List (Option (CMap K W))} {opt : Option (CMap K W)} {t : Tmpl K W}

/-- The path of an event of the instance tree (sec-annex-d-render-components). -/
def evPath (e : Comp.Ev K W) : Path := e.pos.1

theorem runEv_path {u : Path × Nat × UKind × Bool} {e : Comp.Ev K W} (h : Comp.runEv u = some e) :
    evPath e = u.1 := by
  obtain ⟨c, r, k, ran⟩ := u
  unfold Comp.runEv at h
  split at h
  · cases h; rfl
  · cases h

/-- The callbacks of the first flush of a state of a run belong to instances of `instPaths`
    (sec-runusereffects, component.instance.in-place). -/
theorem flush_paths {σ : Nat → Option Nat} {effs : List (Comp.Eff K W)}
    (h : Reach caller opt t σ (flushL effs).2) :
    ∀ e ∈ (flushL effs).1, evPath e ∈ instPaths σ [] t := by
  intro e he
  rw [flushL_events] at he
  obtain ⟨u, hu, hue⟩ := List.mem_filterMap.mp he
  rw [runEv_path hue]
  have : setRan true u ∈ usersL (flushL effs).2 := by
    rw [flushL_users]; exact List.mem_map_of_mem hu
  exact reach_users_dom h (setRan true u) this

section render
variable (P : Prog) (C : RCtx V) (nm : Path → String) (keyJs : Nat → Nat → Js) (mark : Path → String)

/-- **The callbacks of a mount on the machine are those of instances in the DOM of `render`**
    (sec-mount, sec-runusereffects, component.instance.in-place, lifecycle.onmount.timing): for
    every program that defines the components of the translation, every evaluation in which the
    tests of the slots select the keys `σ`, and every initial value of the sources, the machine
    completes the flush of `mount` in a reachable state, `render` succeeds, and every callback that
    the machine runs is that of an instance whose marker is in the DOM that `render` gives. -/
theorem machine_render_mount (σ : Nat → Option Nat) (vals : Nat → M) (k n : Nat) (sc : Scope V)
    (hk : KeysOK C keyJs σ) (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) :
    ∃ st ts, SvelteReactivity.flush (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (Comp.mount σ caller opt t).2)) vals) = .ok st ∧
      SvelteReactivity.Reachable (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M) st ∧
      render P C n sc [tr nm keyJs [] t] = .ok ts ∧
      ∀ e ∈ st.ev.filterMap (runOf (rows (Comp.mount σ caller opt t).2) : Event → Option (Comp.Ev K W)),
        mark (evPath e) ∈ marksL ts := by
  obtain ⟨st, hf, hr, _, he⟩ := machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  obtain ⟨ts, hts, hm⟩ := render_marks P C nm keyJs mark σ hk t n sc hP hd
  refine ⟨st, ts, hf, hr, hts, fun e hm' => ?_⟩
  rw [he] at hm'
  rw [hm]
  exact List.mem_map_of_mem (flush_paths (Reach.mount σ) e hm')

/-- **The callbacks of an update are those of instances in the new DOM of `render`**
    (sec-updatebranchslot, sec-runusereffects, component.instance.in-place, if.update.switch): in
    every state of a run of the instance tree, the callbacks that a step to the keys `σ'` runs are
    a sublist of those that the machine runs when it mounts the tree of `σ'` from its initial state
    (`step_runs_machine`; the step itself is not run on the machine), and each belongs to an
    instance whose marker is in the DOM that `render` gives for `σ'`. The proof composes
    `step_runs_machine` with `render_marks` and `reach_users_dom`. -/
theorem machine_render_step {σ : Nat → Option Nat} {effs : List (Comp.Eff K W)}
    (h : Reach caller opt t σ effs) (σ' : Nat → Option Nat) (vals : Nat → M) (k n : Nat) (sc : Scope V)
    (hk : KeysOK C keyJs σ') (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) :
    ∃ st ts, SvelteReactivity.flush (graphOf (rows (Comp.mount σ' caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (Comp.mount σ' caller opt t).2)) vals) = .ok st ∧
      (flushL (updL σ' effs).2).1.Sublist
        (st.ev.filterMap (runOf (rows (Comp.mount σ' caller opt t).2) : Event → Option (Comp.Ev K W))) ∧
      render P C n sc [tr nm keyJs [] t] = .ok ts ∧
      ∀ e ∈ (flushL (updL σ' effs).2).1, mark (evPath e) ∈ marksL ts := by
  obtain ⟨st, hf, hs⟩ := step_runs_machine (M := M) h σ' vals k
  obtain ⟨ts, hts, hm⟩ := render_marks P C nm keyJs mark σ' hk t n sc hP hd
  refine ⟨st, ts, hf, hs, hts, fun e he => ?_⟩
  rw [hm]
  exact List.mem_map_of_mem (flush_paths (Reach.step σ' h) e he)

/-- **The teardowns of `unmount` on the machine are those of instances in the DOM of `render`**
    (sec-unmount, sec-destroyeffect, lifecycle.ondestroy): in the state of `machine_mount`,
    DestroyEffect of the root effect runs teardowns of instances whose markers are in the DOM that
    `render` gave for the keys of the mount, which is the DOM that `unmount` removes. -/
theorem machine_render_unmount (σ : Nat → Option Nat) (st : St M) (n : Nat) (sc : Scope V)
    (hr : SvelteReactivity.Reachable (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M) st)
    (hM : Mounted (Comp.mount σ caller opt t).2 st)
    (hk : KeysOK C keyJs σ) (hP : CompsOK nm keyJs mark P [] t) (hd : depth t < n) :
    ∃ ts evs, render P C n sc [tr nm keyJs [] t] = .ok ts ∧
      (SvelteReactivity.destroyTop (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        0 st).ev = st.ev ++ evs ∧
      ∀ e ∈ evs.filterMap (tdOfEv (rows (Comp.mount σ caller opt t).2) : Event → Option (Comp.Ev K W)),
        mark (evPath e) ∈ marksL ts := by
  obtain ⟨_, _, evs, he, hu⟩ := machine_unmount (M := M) σ st hr hM
  obtain ⟨ts, hts, hm⟩ := render_marks P C nm keyJs mark σ hk t n sc hP hd
  refine ⟨ts, evs, hts, he, fun e he' => ?_⟩
  rw [unmount_spec (Reach.mount σ)] at hu
  have hu' := (List.cons.inj hu).2
  rw [← hu'] at he'
  obtain ⟨u, hu1, hue⟩ := List.mem_filterMap.mp he'
  have hpath : evPath e = u.1 := by
    split at hue
    · cases hue; rfl
    · cases hue
  have : setRan true u ∈ usersL (flushL (Comp.mount σ caller opt t).2).2 := by
    rw [flushL_users]; exact List.mem_map_of_mem hu1
  rw [hm, hpath]
  exact List.mem_map_of_mem (reach_users_dom (Reach.mount σ) (setRan true u) this)

end render

end SvelteRender.Link
