/-
  Annex D.6 (SvelteRender), package "22-custom-renderers-08": the hypotheses of the theorems of
  `Pkg22CustomRenderers08Events.lean` hold together for a crossing in a container, in and out of the document.
-/
import SvelteRender.Pkg22CustomRenderers08Events

namespace SvelteRender.Pkg22CustomRenderers08.Examples

open SvelteRender.Pkg12Events05

set_option autoImplicit false

/-- Every delay that the specification allows. -/
def dl : String → Bool := fun _ => true

/-- `<div onclick={3} onclickcapture={4}><video onclick={5} onwheel={6}></video></div>`. -/
def app : Tm := .el { key := 1, attrs := [⟨"onclick", 3, {}⟩, ⟨"onclickcapture", 4, {}⟩] }
  (.el { key := 2, media := true, attrs := [⟨"onclick", 5, {}⟩, ⟨"onwheel", 6, {}⟩] } .nil .nil) .nil

/-- A container with the key 9, in which a crossing renders `app`. The body and the window have listeners of user code, 7 and 8. -/
def P0 : CPage := CPage.init.steps dl 5 [.container 9, .op (.on (.obj .body) "click" false 7), .op (.on (.obj .window) "wheel" false 8), .op (.mount app (.key 9))]

/-- After the Flush, detached; and then connected to the body. -/
def P1 : CPage := P0.step dl 5 (.op .flush)
def P2 : CPage := P1.steps dl 5 [.connect 9 (.obj .body)]

theorem reach0 : CReach dl 5 P0 := ⟨_, rfl⟩
theorem reach1 : CReach dl 5 P1 := ⟨[.container 9, .op (.on (.obj .body) "click" false 7), .op (.on (.obj .window) "wheel" false 8), .op (.mount app (.key 9)), .op .flush], rfl⟩

/-- The hypotheses of `container_events` that do not depend on `Q`: the Flush completes. -/
example : (P0.page.step dl 5 .flush).world.broken = false ∧ (P0.page.step dl 5 .flush).world.finished = true := by decide +kernel

/-- The container is 3, the `video` element 5; its event attributes were created before the Flush, and they are in both pages. -/
theorem video : P1.boxes = [3] ∧ (P1.page.world.m.doc.nd 3).parent = none ∧ (P2.page.world.m.doc.nd 3).parent ≠ none ∧
    (∀ Q ∈ [P1, P2], ∃ t ∈ Q.page.world.mounts, t.root = 3 ∧ ∃ it ∈ flat t.root t.live, it.u < (P0.page.step dl 5 .flush).world.m.next ∧ it.node = some 5 ∧
      it.ats[0]? = some (5, ⟨"onclick", 5, {}⟩) ∧ it.ats[1]? = some (5, ⟨"onwheel", 6, {}⟩)) := by decide +kernel

/-- The labels of the handlers that a dispatch calls. -/
def labels (P : CPage) (z : Nat) (t : String) : List Nat := (P.page.world.m.log z t true).map (·.h.lab)

/-- In the detached container all handlers of the content are called, and nothing outside it (`container_confined`); in the
    document those of the body and of the window are called too. -/
example : labels P1 5 "click" = [4, 5, 3] ∧ labels P1 5 "wheel" = [6] ∧ labels P2 5 "click" = [4, 5, 3, 7] ∧ labels P2 5 "wheel" = [6, 8] := by
  decide +kernel

/-- The hypothesis of `container_confined` about the target: the `video` element is inside the container. -/
example : Inside P1.page.world.m.doc 3 5 := .up _ 4 (by decide +kernel) (.up _ 3 (by decide +kernel) .self)

end SvelteRender.Pkg22CustomRenderers08.Examples
