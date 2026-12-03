/-
  Annex D.12 (SvelteElements), custom renderers: snippets across renderers
  (sec-custom-renderer-snippets). A snippet value records the renderer of the component that
  declared it (renderer.snippet.owner); rendering it while another renderer is current crosses
  exactly as a component does (renderer.snippet.cross, `place` of `Crossing.lean`); slot content
  belongs to the renderer of the component that contains the component element
  (renderer.snippet.slots); a render tag in a custom renderer component rejects values that do not
  record a renderer (renderer.snippet.mismatch), and a raw snippet cannot be rendered while a
  custom renderer is current (renderer.snippet.raw).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Full.REvents

namespace SvelteElements.Full

open SvelteElements

/-- The value of the expression of a render tag (sec-custom-renderer-snippets): nullish, a snippet
    that records the renderer of the component that declared it, a snippet created with
    `createRawSnippet` (sec-custom-renderer-foreign-snippets), or any other function (a snippet of
    a component compiled without the feature included). -/
inductive SnipVal where
  | nullish
  | snippet (owner : Rd)
  | raw
  | fn
deriving DecidableEq, Repr

/-- What rendering a value does: nothing (a nullish value with optional chaining), render its
    content with the placement `place current owner` of `Crossing.lean` (in place, or across a
    crossing provided by `embed` or `host`, or the error `renderer_cannot_cross`), render DOM
    content without a recorded renderer, or throw a runtime error (sec-custom-renderer-snippets). -/
inductive SnipOutcome where
  | nothing
  | placed (guest : Rd) (p : Placement)
  | unrecorded
  | error (code : String)
deriving DecidableEq, Repr

/-- A render tag `{@render e()}` (or `{@render e?.()}`) evaluated while `current` is the current
    renderer, in a component whose renderer is `comp` (sec-custom-renderer-snippets,
    sec-render-tag): in a custom renderer component a value that is not nullish and does not
    record a renderer throws `snippet_renderer_mismatch` (renderer.snippet.mismatch); a snippet is
    placed by its owner (renderer.snippet.owner, renderer.snippet.cross); in a DOM component a
    value without a recorded renderer is rendered as DOM content, without the check. -/
def renderTag (comp current : Rd) (v : SnipVal) : SnipOutcome :=
  match v with
  | .nullish => .nothing
  | .snippet owner => .placed owner (place current owner)
  | .raw | .fn =>
    match comp with
    | .custom _ _ _ => .error "snippet_renderer_mismatch"
    | .dom => .unrecorded

/-- A raw snippet rendered by other means than a render tag of a custom renderer component (for
    example as the `failed` snippet of a boundary) while `current` is the current renderer
    (renderer.snippet.raw): an error while a custom renderer is current, DOM content otherwise. -/
def renderRaw (current : Rd) : SnipOutcome :=
  match current with
  | .custom _ _ _ => .error "invalid_snippet_in_custom_renderer"
  | .dom => .unrecorded

/-- renderer.snippet.owner, renderer.snippet.cross, renderer.cross.when: the content of a snippet
    belongs to its owner wherever it is rendered: it is rendered in place exactly when its owner
    is the current renderer, and otherwise across a crossing whose guest is the owner, chosen as
    for a component (`place`); this holds in every component, DOM or custom. -/
theorem snippet_placed (comp current owner : Rd) :
    renderTag comp current (.snippet owner) = .placed owner (place current owner) ∧
      (place current owner = .inPlace ↔ owner = current) := by
  exact ⟨rfl, place_inPlace_iff current owner⟩

/-- renderer.snippet.mismatch: in a custom renderer component, a render tag whose value is not
    nullish and is not a snippet that records a renderer throws `snippet_renderer_mismatch`,
    whatever renderer is current; a nullish value renders nothing. -/
theorem mismatch (id : Nat) (e h : Bool) (current : Rd) (v : SnipVal)
    (hv : v = .raw ∨ v = .fn) :
    renderTag (.custom id e h) current v = .error "snippet_renderer_mismatch" := by
  rcases hv with hv | hv <;> subst hv <;> rfl

/-- renderer.snippet.mismatch ("Render tags in DOM components do not perform this check"). -/
theorem dom_no_check (current : Rd) (v : SnipVal) (hv : v = .raw ∨ v = .fn) :
    renderTag .dom current v = .unrecorded := by
  rcases hv with hv | hv <;> subst hv <;> rfl

/-- renderer.snippet.raw: a raw snippet rendered while a custom renderer is current throws
    `invalid_snippet_in_custom_renderer`; rendered by DOM content it is DOM content. -/
theorem raw_in_custom (id : Nat) (e h : Bool) :
    renderRaw (.custom id e h) = .error "invalid_snippet_in_custom_renderer" ∧
      renderRaw .dom = .unrecorded := ⟨rfl, rfl⟩

/-- The renderer that slot content belongs to (renderer.snippet.slots): the renderer of the
    component whose template contains the component element, for the default slot, named slots
    and slots with `let:` directives alike. -/
def slotOwner (containing : Rd) (_named _withLet : Bool) : Rd := containing

/-- renderer.snippet.slots: slot content rendered by a `<slot>` of a component whose renderer is
    `current` crosses exactly as a snippet of its owner does, named and `let:` slots included. -/
theorem slot_content_crosses (containing current : Rd) (named withLet : Bool) :
    renderTag current current (.snippet (slotOwner containing named withLet)) =
      .placed containing (place current containing) := rfl

/-- Rendering a snippet once per element of `nodes` while its owner `guest` is not current
    (renderer.snippet.cross: "each render of the snippet has its own crossing"): each render is a
    CrossRenderers (sec-crossrenderers, `crossX`) with its own connection, whose node is the
    element of `nodes` (none: no node, so a marker is created, step 6). -/
def renderEach {E R : Type} (guest : Rd) (marker : Nat) (cannot : E)
    (render : XState → XState × Except E R) : XState → List (Option Nat) → XState
  | s, [] => s
  | s, n :: ns => renderEach guest marker cannot render (crossX guest s (.ok n) marker cannot render).1 ns

/-- renderer.snippet.cross, sec-crossrenderers steps 7, 13 and 14: rendering a snippet `k` times
    across renderers (each render with empty content) inserts one node per render into the host
    tree, the node of its own connection or its own marker, registers one teardown per render,
    and leaves the current renderer as it was. -/
theorem each_render_own_crossing {E R : Type} (guest : Rd) (marker : Nat) (cannot : E) (r : R)
    (nodes : List (Option Nat)) (s : XState)
    (hp : place s.current guest = .embed ∨ place s.current guest = .host) :
    (renderEach guest marker cannot (fun st => (st, (.ok r : Except E R))) s nodes).current =
        s.current ∧
      (renderEach guest marker cannot (fun st => (st, (.ok r : Except E R))) s nodes).teardowns =
        s.teardowns + nodes.length ∧
      (renderEach guest marker cannot (fun st => (st, (.ok r : Except E R))) s nodes).hostNodes =
        (nodes.map (·.getD marker)).reverse ++ s.hostNodes := by
  induction nodes generalizing s with
  | nil => simp [renderEach]
  | cons n ns ih =>
    have hstep : (crossX guest s (.ok n) marker cannot (fun st => (st, (.ok r : Except E R)))).1 =
        { s with hostNodes := n.getD marker :: s.hostNodes, teardowns := s.teardowns + 1 } := by
      unfold crossX
      rcases hp with hp | hp <;> rw [hp]
    simp only [renderEach, hstep]
    obtain ⟨a, b, c⟩ :=
      ih ({ s with hostNodes := n.getD marker :: s.hostNodes, teardowns := s.teardowns + 1 }) hp
    refine ⟨a, ?_, ?_⟩
    · rw [b]; simp; omega
    · rw [c]; simp

end SvelteElements.Full
