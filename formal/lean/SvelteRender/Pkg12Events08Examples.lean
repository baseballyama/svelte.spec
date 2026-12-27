/-
  Annex D.6 (SvelteRender), work package 12-events-08: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events08Reqs.lean` are satisfiable. The component is that of the test
  `12-events/teardown-media-spread`, with a `svelte:window` element, inside an if block.
-/
import SvelteRender.Pkg12Events08Reqs

namespace SvelteRender.Pkg12Events08.Examples

open SvelteRender.Pkg12Events08

/-- Every delay that the specification allows. -/
def dl : String → Bool := fun _ => true

/-- Handlers for `play` and `wheel` that are null while the variable 1 is false. -/
def late (l : Nat) : (Nat → Bool) → Merged := fun σ =>
  [("onplay", if σ 1 then some ⟨l, {}, []⟩ else none), ("onwheel", if σ 1 then some ⟨l + 1, {}, []⟩ else none)]

/-- The tag of the `svelte:element`: `video`, or `audio` while the variable 2 is true. -/
def tag : (Nat → Bool) → Option String := fun σ => some (if σ 2 then "audio" else "video")

/-- The condition of the if block. -/
def shown : (Nat → Bool) → Bool := fun σ => σ 0

/-- The branch: a component with `svelte:window`, a `video` element without spread attributes, one with spread
    attributes whose handlers a later update adds, and a `svelte:element`. -/
def branch : Tm :=
  .comp false (.special .window [("onping", ⟨1, {}, []⟩)] .nil)
    (.el ⟨1, "video", .plain [("onplay", ⟨2, {}, []⟩)], []⟩ .nil
      (.el ⟨2, "video", .merged (late 3), [.fire "play" false]⟩ .nil (.dynamic 3 tag (late 5) [] .nil .nil)))

/-- The component. -/
def app : Tm := .ifb shown branch .nil .nil

/-- The page after the mount and a Flush. -/
def W0 : World := World.init.steps dl 5 [.set 0 true, .mount app (.obj .body), .flush]
/-- The page after the update that adds handlers. -/
def W1 : World := W0.steps dl 5 [.set 1 true, .flush]
/-- The page after the if block has removed the elements. -/
def W2 : World := W1.steps dl 5 [.set 0 false, .flush]

theorem reach0 : Reach dl 5 W0 := ⟨_, rfl⟩
theorem reach1 : Reach dl 5 W1 := reach0.steps _

/-- The functions that a dispatch calls, by their labels. -/
def labels (W : World) (x : Nat) (t : String) : List Nat := (W.m.log x t false).filterMap fun c => (W.m.cur c.h).map (·.lab)

/-- The units: the `svelte:window`, the elements with their nodes. -/
example : W0.units.map (fun i => (i.u, i.x, i.what.tear)) = [(0, 1, true), (2, 3, true), (5, 4, true), (7, 5, true)] := by
  decide +kernel

/-- `teardown_media` for a listener that an update has added: nothing is called before the update, the new
    handlers are called after it, and none after the element was destroyed. The `svelte:element` and
    `svelte:window` lose theirs too. -/
theorem later : labels W0 4 "play" = [] ∧ labels W1 4 "play" = [3] ∧ labels W1 4 "wheel" = [4] ∧ labels W1 5 "play" = [5] ∧
    labels W1 1 "ping" = [1] ∧ labels W2 4 "play" = [] ∧ labels W2 4 "wheel" = [] ∧ labels W2 3 "play" = [] ∧
    labels W2 5 "play" = [] ∧ labels W2 1 "ping" = [] := by decide +kernel

/-- The unit of the element with spread attributes is live in `W1`, and the destruction hypothesis of
    `teardown_media` holds. -/
theorem destroyed : (∃ i ∈ W1.units, i.u = 5 ∧ i.what.tear = true ∧ managed i.what "onplay" = true ∧ i.tds.length = 2) ∧
    (∀ j ∈ (W1.steps dl 5 [.set 0 false, .flush]).units, j.u ≠ 5) ∧ 5 < W2.m.next ∧ W2.quiet = true ∧
    W1.quiet = true := by decide +kernel

/-- `calls_while_live`: the program dispatches `play` on the element while it is live and afterwards; the
    first dispatch calls the listener. -/
example : (W1.steps dl 5 [.fire (.key 2) "play" false, .set 0 false, .flush, .fire (.key 2) "play" false]).m.out.map
    (fun f => (f.log.map (·.h.src), f.live)) =
    [([], [0, 2, 5, 7]), ([.attr 5 "onplay" true], [0, 2, 5, 7]), ([], [])] := by decide +kernel

/-- `if_destroys`: the units of the branch have the if block in their context, and its condition is false after
    the Flush. -/
theorem in_branch : ∃ i ∈ W1.units, i.u = 5 ∧ (ifKeys shown, if true then "then" else "else") ∈ i.ctx :=
  ⟨W1.units[2]'(by decide +kernel), List.getElem_mem _, by decide +kernel, .head _⟩

example : GoneFrom dl 5 W2 5 := by
  obtain ⟨i, hi, e, hc⟩ := in_branch
  have := if_destroys reach1 hi (c := shown) (b := true) hc destroyed.2.2.2.1 (by decide +kernel)
  rw [e] at this
  exact this

/-- `flush_destroys`: the variable 0 is false before the Flush; that the Flush completes is not needed. -/
example : GoneFrom dl 5 (stepW dl 5 (W1.steps dl 5 [.set 0 false]) .flush) 5 := by
  have h : ∃ i ∈ (W1.steps dl 5 [.set 0 false]).units, i.u = 5 ∧ (ifKeys shown, "then") ∈ i.ctx :=
    ⟨(W1.steps dl 5 [.set 0 false]).units[2]'(by decide +kernel), List.getElem_mem _, by decide +kernel, .head _⟩
  obtain ⟨i, hi, e, hc⟩ := h
  have := flush_destroys (n := 4) (reach1.steps [.set 0 false]) (by decide +kernel) hi hc (by decide +kernel) (.inl rfl)
  rw [e] at this
  exact this

/-- `teardown_all`: the listener is requested in `W1`, with the mark `true`, and no listener of the unit is after
    the destruction, also when the if block has shown its branch again. -/
example : (∃ r k, r.h.src = .attr 5 k true ∧ Req W1.m r) ∧ ∀ r k b, r.h.src = .attr 5 k b →
    ¬ Req ((W1.steps dl 5 [.set 0 false, .flush]).steps dl 5 [.set 0 true, .flush]).m r := by
  obtain ⟨i, hi, e, ht, hk, _⟩ := destroyed.1
  constructor
  · obtain ⟨m, hm⟩ := (listeners_current reach1 destroyed.2.2.2.2 hi ht hk).mpr (by
      have : ∀ i ∈ W1.units, i.u = 5 → (val (i.attrs.obj W1.m.sig) "onplay").isSome = true := by decide +kernel
      exact this i hi e)
    exact ⟨_, "onplay", by simp [It.ref, e, ht], hm⟩
  · have hd : ∀ j ∈ (W1.steps dl 5 [.set 0 false, .flush]).units, j.u ≠ i.u := by rw [e]; exact destroyed.2.1
    have h := (teardown_all reach1 hi ht hd [.set 0 true, .flush]).1
    rw [e] at h
    exact h

/-- `tag_destroys`: the `svelte:element` has the tag `video` in `W1` and `audio` after the variable 2 changed. -/
example : GoneFrom dl 5 (W1.steps dl 5 [.set 2 true, .flush]) 7 :=
  tag_destroys reach1 (i := W1.units[3]'(by decide +kernel)) (List.getElem_mem _) (tag := tag) (t := "video")
    (.head _) (by decide +kernel) (by decide +kernel)

/-- The new element has the listeners of its own. -/
example : labels (W1.steps dl 5 [.set 2 true, .flush]) 5 "play" = [] ∧
    labels (W1.steps dl 5 [.set 2 true, .flush]) 6 "play" = [5] := by decide +kernel

/-- `unmount_destroys`: a component is mounted, and the page is not broken. -/
example : W1.broken = false ∧ (W1.mounts[0]?).isSome = true ∧ (W1.mounts[0]?.map fun t => (flat noKeys [] t.live).map (·.u)) = some [0, 2, 5, 7] ∧
    labels (W1.steps dl 5 [.unmount 0]) 4 "play" = [] := by decide +kernel

/-- A component whose template throws after a media element was created. -/
def bad : Tm := .el ⟨9, "audio", .merged fun _ => [("onplay", some ⟨9, {}, []⟩)], []⟩ .nil (.fail .nil)

/-- `failed_mount`: `mount` and `hydrate` throw, and had created the unit `W1.m.next`. -/
example : (stepW dl 5 W1 (.mount bad (.obj .body))).errors ≠ W1.errors ∧
    (stepW dl 5 W1 (.hydrate bad (.obj .body))).errors ≠ W1.errors ∧
    W1.m.next < (stepW dl 5 W1 (.mount bad (.obj .body))).m.next := by decide +kernel

/-- An update that throws breaks the page; `flush_quiet` excludes it. -/
example : (World.init.steps dl 5 [.mount (.ifb shown (.fail .nil) .nil .nil) (.obj .body), .set 0 true, .flush]).broken = true ∧
    W1.broken = false ∧ W1.finished = true := by decide +kernel

end SvelteRender.Pkg12Events08.Examples
