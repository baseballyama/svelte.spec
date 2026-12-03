/-
  Annex D.12 (SvelteElements), custom elements beyond props: slots of hosted instances
  (sec-custom-element-slots). The child nodes of the host when the instance is created determine
  the slot names that have content (sec-host-connected step 5), the slots record and the
  `children` prop (step 7); each `slot` element of the template is then instantiated by
  InstantiateHostedSlot (sec-instantiatehostedslot): a native `slot` element with its fallback in
  a shadow root; without one, an empty native `slot` element for a slot that has content and the
  fallback in place otherwise. An instance created as an ordinary component renders slots as in
  any component (ce.slot.regular-instance).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Full.Class

namespace SvelteElements.CE.Full

/-- A child node of the host (sec-host-connected step 5): an element with its `slot` attribute
    (none when it has none), a text node or a comment. -/
inductive HChild where
  | el (slot : Option String)
  | text
  | comment
deriving DecidableEq, Repr

/-- The slot a child of the host is for (sec-host-connected step 5): the value of a non-empty
    `slot` attribute of an element, `"default"` for every other child node. -/
def HChild.slotName : HChild → String
  | .el (some s) => if s = "" then "default" else s
  | _ => "default"

/-- The set `existing` of step 5 of connectedCallback (sec-host-connected). -/
def existing (cs : List HChild) : List String := cs.map HChild.slotName

/-- A `slot` element of the template (sec-instantiatehostedslot, ce.slot.native): its name
    (`"default"` without a `name` attribute) and its fallback content, modelled as text. -/
structure SlotEl where
  name : String
  fallback : List String
deriving DecidableEq, Repr

/-- The slot names of the component (sec-custom-element-compilation-static): the names of the
    `slot` elements of the template, without duplicates. -/
def slotNames (tpl : List SlotEl) : List String := (tpl.map SlotEl.name).eraseDups

/-- The value stored under `children` in [[Data]] (sec-host-connected step 7.a): the slot snippet
    that a previous creation stored, or a value set by the program, truthy or not. -/
inductive ChildrenVal where
  | slotSnippet
  | user (truthy : Bool)
deriving DecidableEq, Repr

/-- ToBoolean of the stored `children` value (sec-host-connected step 7.a; the slot snippet is a
    function). -/
def ChildrenVal.truthy : ChildrenVal → Bool
  | .slotSnippet => true
  | .user b => b

/-- The value of an entry of the slots record (sec-host-connected step 7): `true` for the default
    slot whose content is passed as `children`, or CreateSlotSnippet(name). Both are truthy. -/
inductive SlotVal where
  | yes
  | snippet (name : String)
deriving DecidableEq, Repr

/-- Step 7 of connectedCallback (sec-host-connected): for each slot name of the component that
    has content, an entry of the slots record; for the default slot, unless a truthy `children`
    value is stored, the stored `children` becomes the slot snippet and the entry is true. Returns
    the slots record and the stored `children` value. -/
def slotsRecord (names : List String) (ex : List String) (children : Option ChildrenVal) :
    List (String × SlotVal) × Option ChildrenVal :=
  names.foldl (fun (acc : List (String × SlotVal) × Option ChildrenVal) n =>
    if ex.contains n then
      if n = "default" && !(acc.2.map ChildrenVal.truthy).getD false then
        (acc.1 ++ [("default", .yes)], some .slotSnippet)
      else (acc.1 ++ [(n, .snippet n)], acc.2)
    else acc) ([], children)

/-- A node that a `slot` element of the template renders: a native `slot` element with its
    `name` attribute (none for the default slot) and its children, or text in place
    (sec-instantiatehostedslot, ce.slot.native, ce.slot.no-shadow). -/
inductive SlotOut where
  | slot (name : Option String) (children : List String)
  | text (s : String)
deriving DecidableEq, Repr

/-- The `name` attribute of the native `slot` element for a slot name (sec-instantiatehostedslot
    step 2.a, sec-createslotsnippet): none for `"default"`. -/
def nameAttr (n : String) : Option String := if n = "default" then none else some n

/-- InstantiateHostedSlot(slot, host, anchor) (sec-instantiatehostedslot): with a shadow root, a
    native `slot` element whose children are the fallback (step 2); without one, the slot snippet
    passed for its name, which renders an empty native `slot` element, or the fallback in place
    (step 3). -/
def instantiateSlot (shadow : Bool) (slots : List (String × SlotVal)) (s : SlotEl) : List SlotOut :=
  if shadow then [.slot (nameAttr s.name) s.fallback]
  else if (slots.lookup s.name).isSome then [.slot (nameAttr s.name) []]
  else s.fallback.map .text

/-- The nodes that the `slot` elements of the template render in a hosted instance created with
    the children `cs` of the host (sec-host-connected steps 5 to 7, sec-instantiatehostedslot). -/
def renderSlots (shadow : Bool) (tpl : List SlotEl) (cs : List HChild)
    (children : Option ChildrenVal) : List SlotOut :=
  tpl.flatMap (instantiateSlot shadow (slotsRecord (slotNames tpl) (existing cs) children).1)

/-- A `slot` element of an instance created as an ordinary component (sec-special-elements-legacy,
    ce.slot.regular-instance): the content passed by the parent for its name, else its fallback,
    in place; never a native `slot` element. -/
def regularSlot (passed : String → Option (List String)) (s : SlotEl) : List SlotOut :=
  ((passed s.name).getD s.fallback).map .text

theorem slotsRecord_spec (names ex : List String) :
    ∀ (acc : List (String × SlotVal) × Option ChildrenVal) (k : String),
      ((names.foldl (fun (acc : List (String × SlotVal) × Option ChildrenVal) n =>
        if ex.contains n then
          if n = "default" && !(acc.2.map ChildrenVal.truthy).getD false then
            (acc.1 ++ [("default", .yes)], some .slotSnippet)
          else (acc.1 ++ [(n, .snippet n)], acc.2)
        else acc) acc).1.lookup k).isSome = true ↔
        ((acc.1.lookup k).isSome = true ∨ (k ∈ names ∧ k ∈ ex)) := by
  induction names with
  | nil => intro acc k; simp
  | cons n ns ih =>
    intro acc k
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : ex.contains n = true
    · simp only [hx, ↓reduceIte]
      have hx' : n ∈ ex := by simpa using hx
      split
      · rename_i hd
        have hn : n = "default" := by simpa using (Bool.and_eq_true _ _).mp hd |>.1
        subst hn
        simp only [List.lookup_append]
        by_cases hk : k = "default"
        · subst hk; simp [List.lookup, hx']
        · have hk' : (k == "default") = false := by simpa using hk
          simp [List.lookup, hk', hk]
      · simp only [List.lookup_append]
        by_cases hk : k = n
        · subst hk; simp [List.lookup, hx']
        · have hk' : (k == n) = false := by simpa using hk
          simp [List.lookup, hk', hk]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have hx' : n ∉ ex := by simpa using hx
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp h1 with e | e
          · subst e; exact absurd h2 hx'
          · exact Or.inr ⟨e, h2⟩

/-- ce.slot.slots-object: the slots record (`$$slots` in legacy mode) has an entry, with a truthy
    value, exactly for the slot names of the component for which the host had a child when the
    instance was created. -/
theorem slots_object (tpl : List SlotEl) (cs : List HChild) (children : Option ChildrenVal)
    (k : String) :
    ((slotsRecord (slotNames tpl) (existing cs) children).1.lookup k).isSome = true ↔
      k ∈ tpl.map SlotEl.name ∧ ∃ c ∈ cs, c.slotName = k := by
  unfold slotsRecord
  rw [slotsRecord_spec]
  simp [slotNames, existing, List.mem_eraseDups]

/-- ce.slot.native, ce.slot.fallback: with a shadow root, every `slot` element of the template is
    rendered as a native `slot` element with its name (none for the default slot) and its
    fallback as children, whatever the children of the host. -/
theorem slot_native (tpl : List SlotEl) (cs : List HChild) (children : Option ChildrenVal) :
    renderSlots true tpl cs children = tpl.map fun s => .slot (nameAttr s.name) s.fallback := by
  unfold renderSlots instantiateSlot
  simp [List.flatMap]
  induction tpl with
  | nil => rfl
  | cons s ss ih => simp [List.map_cons, List.flatten_cons, ih]

/-- ce.slot.no-shadow: without a shadow root, a `slot` element for which the host had a child
    when the instance was created renders an empty native `slot` element, and any other renders
    its fallback in place, without a `slot` element. -/
theorem slot_no_shadow (tpl : List SlotEl) (cs : List HChild) (children : Option ChildrenVal)
    (s : SlotEl) (hs : s ∈ tpl) :
    instantiateSlot false (slotsRecord (slotNames tpl) (existing cs) children).1 s =
      if ∃ c ∈ cs, c.slotName = s.name then [.slot (nameAttr s.name) []]
      else s.fallback.map .text := by
  unfold instantiateSlot
  simp only [Bool.false_eq_true, ↓reduceIte]
  have e := slots_object tpl cs children s.name
  by_cases hc : ∃ c ∈ cs, c.slotName = s.name
  · rw [(ite_eq_left (e.mpr ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, hc⟩)), (ite_eq_left hc)]
  · have hn : ¬ ((slotsRecord (slotNames tpl) (existing cs) children).1.lookup s.name).isSome = true :=
      fun x => hc (e.mp x).2
    simp only [Bool.not_eq_true] at hn
    rw [(ite_eq_right (by simp [hn])), (ite_eq_right hc)]

theorem slotsRecord_children (names ex : List String) :
    ∀ (acc : List (String × SlotVal) × Option ChildrenVal),
      (names.foldl (fun (acc : List (String × SlotVal) × Option ChildrenVal) n =>
        if ex.contains n then
          if n = "default" && !(acc.2.map ChildrenVal.truthy).getD false then
            (acc.1 ++ [("default", .yes)], some .slotSnippet)
          else (acc.1 ++ [(n, .snippet n)], acc.2)
        else acc) acc).2 =
        if "default" ∈ names ∧ "default" ∈ ex ∧ (acc.2.map ChildrenVal.truthy).getD false = false
        then some .slotSnippet else acc.2 := by
  induction names with
  | nil => intro acc; simp
  | cons n ns ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : ex.contains n = true
    · simp only [hx, ↓reduceIte]
      have hx' : n ∈ ex := by simpa using hx
      split
      · rename_i hd
        have hn : n = "default" := by simpa using (Bool.and_eq_true _ _).mp hd |>.1
        have ht : (acc.2.map ChildrenVal.truthy).getD false = false := by
          simpa using (Bool.and_eq_true _ _).mp hd |>.2
        subst hn
        simp [hx', ht, ChildrenVal.truthy]
      · rename_i hd
        simp only
        by_cases hn : n = "default"
        · subst hn
          have ht : (acc.2.map ChildrenVal.truthy).getD false = true := by
            simp only [decide_true, Bool.true_and, Bool.not_eq_true'] at hd
            simpa using hd
          simp [ht]
        · simp only [List.mem_cons]
          by_cases hdn : "default" ∈ ns ∧ "default" ∈ ex ∧ (acc.2.map ChildrenVal.truthy).getD false = false
          · simp [hdn]
          · rw [(ite_eq_right hdn), ite_eq_right]
            rintro ⟨h1 | h1, h2, h3⟩
            · exact hn h1.symm
            · exact hdn ⟨h1, h2, h3⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have hx' : n ∉ ex := by simpa using hx
      by_cases hdn : "default" ∈ ns ∧ "default" ∈ ex ∧ (acc.2.map ChildrenVal.truthy).getD false = false
      · rw [(ite_eq_left hdn), ite_eq_left ⟨List.mem_cons_of_mem _ hdn.1, hdn.2⟩]
      · rw [(ite_eq_right hdn), ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        rcases List.mem_cons.mp h1 with e | e
        · subst e; exact hx' h2
        · exact hdn ⟨e, h2, h3⟩

/-- ce.slot.children: the instance receives the slot snippet as its `children` prop (stored in
    [[Data]]) exactly when the component has a default `slot` element, the host has a child for
    the default slot, and no truthy `children` value is stored; otherwise the stored value is
    left as it is. A stored slot snippet is truthy, so it is kept and passed again at later
    creations, also when the host no longer has children. -/
theorem slot_children (tpl : List SlotEl) (cs : List HChild) (children : Option ChildrenVal) :
    (slotsRecord (slotNames tpl) (existing cs) children).2 =
      if "default" ∈ tpl.map SlotEl.name ∧ (∃ c ∈ cs, c.slotName = "default") ∧
          (children.map ChildrenVal.truthy).getD false = false
      then some .slotSnippet else children := by
  unfold slotsRecord
  rw [slotsRecord_children]
  simp [slotNames, existing, List.mem_eraseDups]

/-- ce.slot.children (later creations): once the slot snippet is stored, a later creation keeps
    it, whatever the children of the host are then. -/
theorem slot_children_kept (tpl : List SlotEl) (cs : List HChild) :
    (slotsRecord (slotNames tpl) (existing cs) (some .slotSnippet)).2 = some .slotSnippet := by
  rw [slot_children]
  simp [ChildrenVal.truthy]

/-- ce.slot.regular-instance: an instance created as an ordinary component never renders a native
    `slot` element: the content passed by the parent, else the fallback, is rendered in place. -/
theorem slot_regular (passed : String → Option (List String)) (s : SlotEl) :
    ∀ o ∈ regularSlot passed s, ∃ t, o = .text t := by
  intro o ho
  unfold regularSlot at ho
  obtain ⟨t, _, e⟩ := List.mem_map.mp ho
  exact ⟨t, e.symm⟩

end SvelteElements.CE.Full
