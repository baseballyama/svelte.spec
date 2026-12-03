/-
  Annex D.12 (SvelteElements): where content is rendered, and crossings.

  When a component or a snippet is rendered, its renderer is compared by identity with the
  current renderer: the content is rendered in place when they are the same, and otherwise across
  a crossing, whose connection comes from the guest's `embed`, else from the host's `host`, else
  rendering throws `renderer_cannot_cross` (sec-custom-renderer-component-instantiation,
  sec-crossrenderers). This file models that choice, the marker that replaces a missing
  connection node, and the order of the teardown of a crossing.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-crossings).
-/
import SvelteElements.Renderer

namespace SvelteElements

/-- A renderer as the implementation sees it when it chooses where to render
    (sec-custom-renderers-terms): the DOM (null), or a custom renderer object, identified by its
    identity `id`, with whether it has an `embed` and a `host` method (sec-renderer-objects). -/
inductive Rd where
  | dom
  | custom (id : Nat) (hasEmbed hasHost : Bool)
deriving DecidableEq, Repr

/-- Whether a renderer has an `embed` method (sec-renderer-objects; the DOM has none). -/
def Rd.embed? : Rd → Bool
  | .dom => false
  | .custom _ e _ => e

/-- Whether a renderer has a `host` method (sec-renderer-objects; the DOM has none). -/
def Rd.host? : Rd → Bool
  | .dom => false
  | .custom _ _ h => h

/-- How content whose renderer is `guest` is rendered while `current` is the current renderer
    (sec-custom-renderer-component-instantiation step 1, sec-crossrenderers steps 3 to 5): in
    place; across a crossing whose connection the guest's `embed` returns; across a crossing whose
    connection the host's `host` returns; or not at all, with the runtime error
    `renderer_cannot_cross`. -/
inductive Placement where
  | inPlace
  | embed
  | host
  | cannotCross
deriving DecidableEq, Repr

/-- The choice of sec-custom-renderer-component-instantiation and sec-crossrenderers (renderer
    compared by identity, renderer.cross.when; `embed` of the guest first, renderer.cross.embed;
    then `host` of the host, renderer.cross.host; otherwise renderer.cross.error). -/
def place (current guest : Rd) : Placement :=
  if guest = current then .inPlace
  else if guest.embed? then .embed
  else if current.host? then .host
  else .cannotCross

/-- The kind of the marker node inserted into the host tree when the connection has no `node`
    (sec-crossrenderers step 6, renderer.cross.no-node): an empty text node in the DOM, a comment
    created with `createComment` in a custom renderer. -/
def markerKind : Rd → NewKind
  | .dom => .text ""
  | .custom _ _ _ => .comment ""

/-- What the teardown of a crossing does, in order (sec-crossrenderers step 14,
    renderer.cross.teardown): unregister the crossing, remove the guest nodes from the container
    (start marker, content, end marker), remove the node from the host tree, end the delegation
    root of a DOM guest, and call `destroy` if the connection has one. -/
inductive TeardownStep where
  | unregister
  | removeGuest (x : Nat)
  | removeHostNode
  | endDelegation
  | destroy
deriving DecidableEq, Repr

/-- The teardown steps of a crossing before `destroy` (sec-crossrenderers step 14 a to c). -/
def teardownPre (guest : Rd) (guestNodes : List Nat) : List TeardownStep :=
  [.unregister] ++ guestNodes.map .removeGuest ++ [.removeHostNode] ++
    (if guest = .dom then [.endDelegation] else [])

/-- The teardown steps of a crossing whose guest nodes are `guestNodes` (sec-crossrenderers step
    14). -/
def teardown (guest : Rd) (guestNodes : List Nat) (hasDestroy : Bool) : List TeardownStep :=
  teardownPre guest guestNodes ++ (if hasDestroy then [.destroy] else [])

theorem teardownPre_no_destroy (guest : Rd) (nodes : List Nat) :
    (teardownPre guest nodes).count .destroy = 0 := by
  unfold teardownPre
  cases h : decide (guest = .dom) <;> simp_all [List.count_eq_zero]

/-- renderer.cross.when, renderer.construct.components: content is rendered in place exactly
    when its renderer is the current renderer. -/
theorem place_inPlace_iff (current guest : Rd) : place current guest = .inPlace ↔ guest = current := by
  unfold place
  by_cases h : guest = current
  · simp [h]
  · constructor
    · intro e
      simp only [h, ↓reduceIte] at e
      split at e <;> (try split at e) <;> cases e
    · intro e; exact absurd e h

/-- renderer.cross.embed: across a crossing, a guest with `embed` provides the connection, and the
    host's `host` is not used. -/
theorem place_embed (current guest : Rd) (hne : guest ≠ current) (he : guest.embed? = true) :
    place current guest = .embed := by
  unfold place
  simp [hne, he]

/-- renderer.cross.host: otherwise a host with `host` provides the connection. -/
theorem place_host (current guest : Rd) (hne : guest ≠ current) (he : guest.embed? = false)
    (hh : current.host? = true) : place current guest = .host := by
  unfold place
  simp [hne, he, hh]

/-- renderer.cross.error: rendering throws `renderer_cannot_cross` exactly when the renderers
    differ, the guest has no `embed` and the host has no `host`. -/
theorem place_cannotCross_iff (current guest : Rd) :
    place current guest = .cannotCross ↔
      guest ≠ current ∧ guest.embed? = false ∧ current.host? = false := by
  unfold place
  by_cases h : guest = current
  · simp [h]
  · by_cases he : guest.embed? = true
    · simp [h, he]
    · have he' : guest.embed? = false := by simpa using he
      by_cases hh : current.host? = true
      · simp [h, he', hh]
      · have hh' : current.host? = false := by simpa using hh
        simp [h, he', hh']

/-- renderer.cross.mount-dom-target, renderer.mount.class-component: custom renderer content
    whose renderer has no `embed` cannot be rendered inside the DOM. -/
theorem dom_host_needs_embed (id : Nat) (e h : Bool) :
    place .dom (.custom id e h) = (if e then .embed else .cannotCross) := by
  unfold place
  cases e <;> simp [Rd.embed?, Rd.host?]

/-- renderer.cross.teardown: `destroy` is called at most once, and when it is called it is the
    last step, after the guest content and the host node have been removed. -/
theorem teardown_destroy_last (guest : Rd) (nodes : List Nat) :
    (teardown guest nodes true).getLast? = some .destroy ∧
      (teardown guest nodes true).count .destroy = 1 ∧
      (teardown guest nodes false).count .destroy = 0 := by
  unfold teardown
  have h := teardownPre_no_destroy guest nodes
  refine ⟨by simp, ?_, ?_⟩ <;> simp [List.count_append, h]

end SvelteElements
