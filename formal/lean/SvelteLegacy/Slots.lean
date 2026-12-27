/-
  Annex D (SvelteLegacy): slots (sec-legacy-slots): the slot content of a component element
  divided by slot name (sec-slot-attribute), the slot map, RenderSlotElement
  (sec-renderslotelement) and `$$slots` (sec-legacy-dollar-slots).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import Lean.Data.Json

namespace SvelteLegacy

/-- A direct child of a component element, as far as the division into slots is concerned
    (sec-slot-attribute, sec-legacy-slots-interop):

* `node slot renders`: a node; `slot` is the text of its `slot` attribute when it is an element
  (or component, `svelte:fragment`, slot element) whose `slot` attribute is text, and `none`
  otherwise; `renders` is whether it renders at least one node (false for white space text,
  and for a `svelte:fragment` whose content renders nothing);
* `snippet name`: a snippet block named `name`. -/
inductive SlotChild where
  | node (slot : Option String) (renders : Bool)
  | snippet (name : String)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- How a slot is filled in the slot map (sec-slot-element-runtime): by slot content (a slot
    function) or by a snippet block (the value true, sec-legacy-slots-interop). -/
inductive SlotFill where
  | content
  | snippet
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The slot that a child belongs to: the text of its `slot` attribute, or `default`
    (sec-slot-attribute); the slot that a snippet block marks: its name, or `default` for
    `children` (sec-legacy-slots-interop). -/
def SlotChild.slotName : SlotChild → String
  | .node (some n) _ => n
  | .node none _ => "default"
  | .snippet "children" => "default"
  | .snippet n => n

/-- The entry of the slot map for the slot `name` (sec-slot-attribute, sec-legacy-slots-interop):
    a slot function if a node of the slot renders at least one node, true (a snippet) if none does
    and a snippet block marks it, and absent otherwise. A slot with both content and a snippet block
    of its name is filled by the content. -/
def fillOf (cs : List SlotChild) (name : String) : Option SlotFill :=
  if cs.any fun c => match c with
      | .node _ r => r && decide (c.slotName = name)
      | _ => false then some .content
  else if cs.any fun c => match c with
      | .snippet _ => decide (c.slotName = name)
      | _ => false then some .snippet
  else none

/-- What a slot element renders (RenderSlotElement steps 5 to 7, sec-renderslotelement). -/
inductive SlotOutcome where
  | snippet
  | content
  | fallback
  | empty
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- RenderSlotElement (sec-renderslotelement) for a slot element with slot name `name` and,
    if `hasFallback`, fallback content, in a component whose element has the children `cs`. -/
def renderSlot (cs : List SlotChild) (name : String) (hasFallback : Bool) : SlotOutcome :=
  match fillOf cs name with
  | some .snippet => .snippet
  | some .content => .content
  | none => if hasFallback then .fallback else .empty

/-- Whether the props object has a `children` property with a truthy value
    (sec-legacy-dollar-slots, sec-component-children): the parent passes the default slot
    content (or a snippet block named `children`) as `children` whenever the slot map has an entry
    for `default` (with `let:` directives, a function that throws, which is also truthy,
    legacy.let.children-invalid), or passes a truthy `children` attribute (`explicitChildren`). -/
def hasChildren (cs : List SlotChild) (explicitChildren : Bool) : Bool :=
  explicitChildren || (fillOf cs "default").isSome

/-- The property `name` of `$$slots` (sec-legacy-dollar-slots): `default` is true if the props
    object has a truthy `children` property (`hasChildren`), and every key of the slot map is
    true. -/
def dollarSlots (cs : List SlotChild) (explicitChildren : Bool) (name : String) : Bool :=
  (name == "default" && hasChildren cs explicitChildren) || (fillOf cs name).isSome

/-- The slot map has no entry for a slot exactly when no snippet block marks it and no node of
    the slot renders anything (sec-slot-attribute). -/
theorem fillOf_none_iff (cs : List SlotChild) (name : String) :
    fillOf cs name = none ↔
      ∀ c ∈ cs, c.slotName = name → match c with
        | .snippet _ => False
        | .node _ r => r = false := by
  unfold fillOf
  constructor
  · intro h c hc hn
    split at h
    · simp at h
    · rename_i h1
      split at h
      · simp at h
      · rename_i h2
        cases c with
        | snippet n => exact h2 (List.any_eq_true.2 ⟨_, hc, by simp [hn]⟩)
        | node s r =>
          cases r with
          | false => rfl
          | true => exact absurd (List.any_eq_true.2 ⟨_, hc, by simp [hn]⟩) h1
  · intro h
    have h1 : (cs.any fun c => match c with
        | .snippet _ => decide (c.slotName = name)
        | _ => false) = false := by
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨c, hc, hcn⟩ := List.any_eq_true.1 ha
      cases c with
      | snippet n => exact h _ hc (by simpa using hcn)
      | node _ _ => simp at hcn
    have h2 : (cs.any fun c => match c with
        | .node _ r => r && decide (c.slotName = name)
        | _ => false) = false := by
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨c, hc, hcn⟩ := List.any_eq_true.1 ha
      cases c with
      | snippet _ => simp at hcn
      | node s r =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcn
        have := h _ hc hcn.2
        simp only at this
        rw [this] at hcn
        cases hcn.1
    simp [h1, h2]

/-- **Content wins over a snippet block** (sec-legacy-slots-interop): if a node of the slot renders
    at least one node, a slot element renders the content of the slot, also when a snippet block
    marks the slot. -/
theorem renderSlot_both {cs : List SlotChild} {name : String} {s : Option String} (hasFallback : Bool)
    (hc : .node s true ∈ cs) (hn : (SlotChild.node s true).slotName = name) :
    renderSlot cs name hasFallback = .content := by
  have h : (cs.any fun c => match c with
      | .node _ r => r && decide (c.slotName = name)
      | _ => false) = true := List.any_eq_true.2 ⟨_, hc, by simp [hn]⟩
  unfold renderSlot fillOf
  simp only [h, ite_true]

/-- **Fallback content** (legacy.slot.fallback). A slot element renders its fallback content
    exactly when no snippet block marks its slot and no node of its slot renders anything; in
    particular default slot content that consists only of white space text is no content. -/
theorem renderSlot_fallback (cs : List SlotChild) (name : String) :
    renderSlot cs name true = .fallback ↔
      ∀ c ∈ cs, c.slotName = name → match c with
        | .snippet _ => False
        | .node _ r => r = false := by
  rw [← fillOf_none_iff]
  unfold renderSlot
  cases fillOf cs name with
  | none => simp
  | some f => cases f <;> simp

/-- **$$slots agrees with slot elements** (legacy.slots-object, legacy.slot.fallback). When the
    parent passes no `children` attribute, `$$slots` has a true property for a slot exactly when a
    slot element for that slot renders the content passed by the parent (slot content or a
    snippet) rather than its fallback content: the `children` property that the parent passes for
    the default slot content does not make `default` true for content that renders nothing. -/
theorem dollarSlots_iff (cs : List SlotChild) (name : String) (hasFallback : Bool) :
    dollarSlots cs false name = true ↔
      (renderSlot cs name hasFallback = .content ∨ renderSlot cs name hasFallback = .snippet) := by
  have h1 : dollarSlots cs false name = (fillOf cs name).isSome := by
    unfold dollarSlots hasChildren
    by_cases hn : name = "default"
    · subst hn; cases fillOf cs "default" <;> simp
    · simp [hn]
  rw [h1]
  unfold renderSlot
  cases h : fillOf cs name with
  | none => cases hasFallback <;> simp
  | some f => cases f <;> simp

/-- **A `children` attribute counts as default content for `$$slots`**
    (sec-legacy-dollar-slots). With a truthy `children` attribute, `$$slots.default` is true,
    whatever the children of the component element; a slot element of the default slot still
    renders its fallback content when the slot map has no entry for `default`
    (sec-renderslotelement step 7). -/
theorem dollarSlots_children (cs : List SlotChild) :
    dollarSlots cs true "default" = true ∧
      (fillOf cs "default" = none → renderSlot cs "default" true = .fallback) := by
  refine ⟨by simp [dollarSlots, hasChildren], fun h => by simp [renderSlot, h]⟩

end SvelteLegacy
