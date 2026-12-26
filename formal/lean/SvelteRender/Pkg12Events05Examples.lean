/-
  Annex D.6 (SvelteRender), work package 12-events-05: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events05Reqs.lean` are satisfiable, on programs that mount one component into the body.
  The implementation delays all listeners that it may delay.
-/
import SvelteRender.Pkg12Events05Reqs

namespace SvelteRender.Pkg12Events05.Examples

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events05
open SvelteRender.Pkg12Events03 (delegates)

/-- Every delay that the specification allows. -/
def dl : String → Bool := fun _ => true

/-- The `video` element: a delayed, a delegated and a direct event attribute, a binding, and an action that
    dispatches a `wheel` event. -/
def videoD : ElD where
  key := 1
  media := true
  attrs := [⟨"onwheel", 3, {}⟩, ⟨"onclick", 4, {}⟩, ⟨"ontimeupdate", 5, {}⟩]
  binds := [⟨["timeupdate"], 1⟩]
  acts := [.fire "wheel" true]

/-- The component: a child component with a `svelte:window` element, its own `svelte:window` element, and
    the `video` element in an if block on the variable 0. -/
def app : Tm := .comp false (.special .window [⟨"onwheel", 2, {}⟩] .nil)
  (.special .window [⟨"onwheel", 1, {}⟩] (.ifb 0 (.el videoD .nil .nil) .nil .nil))

/-- The page before the Flush. -/
def P0 : Page := Page.init.steps dl 5 [.set 0 true, .mount app (.obj .body)]

/-- The page after the Flush. -/
def P1 : Page := P0.step dl 5 .flush

theorem reach0 : Reach dl 5 P0 := ⟨_, rfl⟩
theorem reach1 : Reach dl 5 P1 := reach0.step .flush

/-- The Flush completes (`attach_timing`). -/
theorem complete : P1.world.broken = false ∧ P1.world.finished = true := by decide +kernel

/-- The unit of the `video` element, its node, and the listeners of its event attributes, none of which was
    added when it was created. -/
theorem video : ∃ it ∈ P1.units, it.u = 4 ∧ it.u < P1.m.next ∧ it.node = some 3 ∧ it.tear = true ∧
    it.ats[0]? = some (3, ⟨"onwheel", 3, {}⟩) ∧ it.ats[1]? = some (3, ⟨"onclick", 4, {}⟩) := by decide +kernel

example : P0.m.queue.map (fun p => (p.node, p.h.lab)) = [(1, 1), (1, 2), (3, 3)] := by decide +kernel

/-- The handlers that a dispatch calls, by their labels; those of bindings have the label 0. -/
def labels (P : Page) (z : Nat) (t : String) : List Nat := (P.m.log z t true).map (·.h.lab)

/-- `attach_timing`: the delayed and the delegated handler are called; the special elements of the parent
    before those of the child (`parent_first`); the binding before the event attribute
    (`after_bindings`). -/
theorem calls : labels P1 3 "wheel" = [3, 1, 2] ∧ labels P1 3 "click" = [4] ∧ labels P1 3 "timeupdate" = [0, 5] ∧
    labels P0 3 "wheel" = [] := by decide +kernel

/-- `before_actions`: the action dispatched an event, and it reached the attribute. -/
theorem action : ∃ f ∈ P1.m.out, f.by_ = some (4, 3, videoD.attrs) ∧ f.type = "wheel" ∧ f.log.map (·.h.lab) = [3, 1, 2] := by
  decide +kernel

/-- `observes_binding`: a dispatch with a call of a binding and a call of an event attribute of the same
    element. -/
example : ∃ f ∈ (P1.step dl 5 (.fire (.key 1) "timeupdate" false (some true))).m.out,
    (∃ c ∈ f.log, c.h.src = .attr 4 2 true ∧ c.capture = false) ∧ (∃ b ∈ f.log, b.h.src = .bind 4 1) ∧
    f.seen.map (fun p => p.2 1) = [true] := by decide +kernel

/-- The page after the condition of the if block changed. -/
def P2 : Page := P1.steps dl 5 [.set 0 false]

/-- `if_destroys`: the `video` element is in the branch whose condition changes, and the Flush completes. -/
example : (∃ t ∈ P2.world.mounts, Under 0 true 4 t.live) ∧ (P2.step dl 5 .flush).world.broken = false ∧
    (P2.step dl 5 .flush).world.finished = true ∧ (P2.step dl 5 .flush).m.sig 0 ≠ true := by
  refine ⟨⟨P2.world.mounts.head (by decide +kernel), List.head_mem _, ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact .inl (.inr (.inl ⟨rfl, rfl, by decide +kernel⟩))

/-- `teardown_media`: the unit of the `video` element was created and is not live, and the element still
    exists, so that the program can dispatch an event on it. -/
theorem destroyed : 4 < (P2.step dl 5 .flush).m.next ∧ (∀ it ∈ (P2.step dl 5 .flush).units, it.u ≠ 4) ∧
    (P2.step dl 5 .flush).m.node (.key 1) = some 3 ∧ labels (P2.step dl 5 .flush) 3 "wheel" = [] ∧
    labels P2 3 "wheel" = [3, 1, 2] := by decide +kernel

/-- `teardown_unit`: the unit of the `video` element is live before the Flush and not after it. -/
example : (∃ it ∈ P2.units, it.u = 4 ∧ it.tear = true) ∧
    ∀ i ∈ (P2.steps dl 5 [.flush]).units, i.u ≠ 4 := by decide +kernel

/-- `unmount_destroys`: a component is mounted. -/
example : (P1.world.mounts[0]?).isSome = true ∧ (P1.step dl 5 (.unmount 0)).units = [] := by decide +kernel

/-- `on_reached` and `removed_never`: user code adds a delayed listener to the Window; a microtask
    checkpoint adds it; or it is removed before. -/
theorem user_listener : P1.world.broken = false ∧ P1.m.node (.obj .window) = some 1 ∧
    (P1.step dl 5 (.on (.obj .window) "wheel" false 7)).m.handles[0]? = some ⟨1, P1.m.next⟩ ∧
    labels (P1.step dl 5 (.on (.obj .window) "wheel" false 7)) 1 "wheel" = [1, 2] ∧
    labels (P1.steps dl 5 [.on (.obj .window) "wheel" false 7, .microtask]) 1 "wheel" = [1, 2, 7] ∧
    labels (P1.steps dl 5 [.on (.obj .window) "wheel" false 7, .off 0, .microtask]) 1 "wheel" = [1, 2] := by
  decide +kernel

/-- Both kinds of checkpoints. -/
example : Checkpoint dl 5 P0 .flush ∧ Checkpoint dl 5 P0 .microtask :=
  ⟨⟨by decide +kernel, .inr ⟨rfl, complete⟩⟩, ⟨by decide +kernel, .inl rfl⟩⟩

/-- `listener_added`: a listener that is still to be added before the Flush. -/
example : ∃ e ∈ P1.m.ms 1 "wheel", e.2.id < P0.m.next := by decide +kernel

/-- `parent_first`: the instance 0 renders the instance 2, and both have a listener on the Window. -/
example : ∃ t ∈ P1.world.mounts, Renders t.live 0 2 :=
  ⟨P1.world.mounts.head (by decide +kernel), List.head_mem _, .inl ⟨rfl, by decide +kernel⟩⟩

example : (P1.m.ms 1 "wheel").map (fun e => (e.2.id, e.2.src)) = [(1, .attr 0 0 true), (3, .attr 2 0 true)] := by
  decide +kernel

/-- A component whose template throws after its child was instantiated. -/
def bad : Tm := .comp false (.special .window [⟨"onwheel", 2, {}⟩] .nil)
  (.special .window [⟨"onwheel", 1, {}⟩] (.fail .nil))

/-- `attached_before_actions`: an action dispatched an event. -/
example : ∃ f ∈ P1.m.out, f.by_ ≠ none := by decide +kernel

/-- `not_mounted`: `mount` mounts nothing. -/
example : (P1.step dl 5 (.mount bad (.obj .body))).world.mounts.length = P1.world.mounts.length := by decide +kernel

/-- `failed_mount`: `mount` and `hydrate` throw; they had requested listeners. -/
example : (P1.step dl 5 (.mount bad (.obj .body))).world.errors ≠ P1.world.errors ∧
    (P1.step dl 5 (.hydrate bad (.obj .body))).world.errors ≠ P1.world.errors ∧
    ((build dl false 2 (.comp false bad .nil) P1.m).1.ms 1 "wheel").map (·.2.lab) = [1, 2, 1, 2] ∧
    ((P1.step dl 5 (.mount bad (.obj .body))).m.ms 1 "wheel").map (·.2.lab) = [1, 2] := by decide +kernel

/-- A component whose hydration finds a mismatch after its child was instantiated. -/
def differs : Tm := .comp false (.special .window [⟨"onwheel", 2, {}⟩] .nil)
  (.special .window [⟨"onwheel", 1, {}⟩] (.mismatch .nil))

/-- `mounted_once`: the recovery mounts the component, with one listener for each event attribute. -/
example : (Page.init.step dl 5 (.hydrate differs (.obj .body))).world.mounts.length = 1 ∧
    (build dl true 2 (.comp false differs .nil) Page.init.m).2.2 = .mismatch ∧
    ((Page.init.step dl 5 (.hydrate differs (.obj .body))).m.ms 1 "wheel").map (·.2.lab) = [1, 2] := by
  decide +kernel

end SvelteRender.Pkg12Events05.Examples
