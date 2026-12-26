/-
  Annex D.12 (SvelteElements), custom elements in templates (sec-custom-element-data): how the
  template of any component applies an attribute to a custom element that it renders,
  SetCustomElementData (sec-setcustomelementdata), and how a spread attribute applies its
  properties to a custom element (ce.data.spread). JavaScript values are those of an oracle:
  their kind (`typeof`, with null apart) and ToString.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Full.Class

namespace SvelteElements.CE.Full

/-- The kind of a JavaScript value as SetCustomElementData distinguishes it (ECMA-262 `typeof`,
    with null apart; arrays and other objects are objects; functions have [[Call]];
    sec-setcustomelementdata step 4). -/
inductive JKind where
  | undef
  | null
  | prim
  | object
  | function
deriving DecidableEq, Repr

/-- The values of a template attribute, for an abstract type `W`: their kind and ToString, an
    oracle for the ECMAScript operations that sec-setcustomelementdata steps 4 and 7 use
    (`typeof`, [[Call]], ToString). -/
structure DOracle (W : Type) where
  kind : W → JKind
  toStr : W → String

variable {W : Type}

/-- What SetCustomElementData does to the element (sec-setcustomelementdata steps 5 to 7): assign
    the property, remove the attribute, set the attribute to a String, or nothing (the String it
    would set is the one it last set). -/
inductive DataAct (W : Type) where
  | prop (v : W)
  | removeAttr
  | setAttr (s : String)
  | nothing

/-- The state of SetCustomElementData for the elements of a document (sec-setcustomelementdata):
    the keys found defined by a previous call (step 3), and, per element, the value it last set
    for each attribute (step 7). -/
structure DataMemo where
  seen : List String
  last : List (String × String)

/-- The key of a custom element (sec-setcustomelementdata step 2, ce.data.is-attribute): its `is`
    attribute when it has one, its local name otherwise. -/
def ceKey (localName : String) (isAttr : Option String) : String :=
  match isAttr with
  | some k => if k = "" then localName else k
  | none => localName

/-- The action of SetCustomElementData (sec-setcustomelementdata steps 3 to 7): `known` is
    whether the key is defined or was found defined before (step 3), `setters` is SetterNames(el)
    (sec-setternames), `last` the Strings this algorithm last set on the element. -/
def ceAct (D : DOracle W) (known : Bool) (setters : List String) (last : List (String × String))
    (name : String) (v : W) : DataAct W :=
  let useProperty := if known then setters.contains name else decide (D.kind v = .object)
  if useProperty then .prop v
  else if D.kind v = .undef ∨ D.kind v = .null then .removeAttr
  else if getAttr name last = some (D.toStr v) then .nothing
  else .setAttr (D.toStr v)

/-- SetCustomElementData(el, name, value) (sec-setcustomelementdata): `defined` is whether
    `customElements.get(key)` is not undefined. Returns the action and the new memo (step 3
    records a key found defined; step 7 records the String set). A removal by step 6 forgets the
    String last set, which step 7 does not say (see `setCEDataLiteral`,
    sec-annex-d-elements-full-findings). -/
def setCEData (D : DOracle W) (key : String) (defined : Bool) (setters : List String)
    (m : DataMemo) (name : String) (v : W) : DataAct W × DataMemo :=
  let a := ceAct D (defined || m.seen.contains key) setters m.last name v
  (a, { seen := if defined && !m.seen.contains key then key :: m.seen else m.seen,
        last := match a with
          | .removeAttr => remAttr name m.last
          | .setAttr s => setAttr name s m.last
          | _ => m.last })

/-- ce.data.setter, ce.data.case: on a defined custom element with a setter named like the
    attribute (with its case as written), the value is assigned to that property, unchanged. -/
theorem data_setter (D : DOracle W) (key name : String) (setters : List String) (m : DataMemo)
    (v : W) (hs : name ∈ setters) :
    (setCEData D key true setters m name v).1 = .prop v := by
  simp [setCEData, ceAct, hs]

/-- ce.data.defined-no-setter: on a defined custom element without such a setter, a value that is
    not nullish is set as an attribute converted to a String (unless that String is the one this
    algorithm last set), never assigned as a property; a nullish value removes the attribute. -/
theorem data_defined_no_setter (D : DOracle W) (key name : String) (setters : List String)
    (m : DataMemo) (v : W) (hs : name ∉ setters) :
    (setCEData D key true setters m name v).1 =
      if D.kind v = .undef ∨ D.kind v = .null then .removeAttr
      else if getAttr name m.last = some (D.toStr v) then .nothing else .setAttr (D.toStr v) := by
  simp [setCEData, ceAct, hs]

/-- ce.data.undefined-object: on a custom element that is not defined (and was not found defined
    before), an object value (an array included, not a function) is assigned to the property of
    the same name. -/
theorem data_undefined_object (D : DOracle W) (key name : String) (setters : List String)
    (m : DataMemo) (v : W) (hk : key ∉ m.seen) (ho : D.kind v = .object) :
    (setCEData D key false setters m name v).1 = .prop v := by
  simp [setCEData, ceAct, hk, ho]

/-- ce.data.undefined-primitive: on a custom element that is not defined, a value that is not an
    object (a primitive or a function) is set as an attribute converted to a String, and undefined
    or null removes the attribute; nothing is assigned as a property. -/
theorem data_undefined_primitive (D : DOracle W) (key name : String) (setters : List String)
    (m : DataMemo) (v : W) (hk : key ∉ m.seen) (ho : D.kind v ≠ .object) :
    (setCEData D key false setters m name v).1 =
      if D.kind v = .undef ∨ D.kind v = .null then .removeAttr
      else if getAttr name m.last = some (D.toStr v) then .nothing else .setAttr (D.toStr v) := by
  simp [setCEData, ceAct, hk, ho]

/-- Step 3 of sec-setcustomelementdata: once an element with a key was found defined, later
    calls for that key decide by the setters, as for a defined element. -/
theorem data_seen_sticky (D : DOracle W) (key name name' : String) (setters : List String)
    (m : DataMemo) (v w : W) (d : Bool) :
    key ∈ (setCEData D key true setters m name v).2.seen ∧
      ∀ m', key ∈ m'.seen → (setCEData D key d setters m' name' w).1 =
        (setCEData D key true setters m' name' w).1 := by
  refine ⟨?_, fun m' hm => ?_⟩
  · by_cases hk : key ∈ m.seen <;> simp [setCEData, hk]
  · simp [setCEData, hm]

/-- ce.data.update: SetCustomElementData is performed again with each new value; after it set the
    attribute to `s`, a new value that is set as an attribute rewrites it exactly when its String
    differs from `s`. -/
theorem data_update_rewrites (D : DOracle W) (key name : String) (defined : Bool)
    (setters : List String) (m : DataMemo) (v : W) (s : String)
    (hu : (setCEData D key defined setters m name v).1 = .setAttr s) :
    getAttr name (setCEData D key defined setters m name v).2.last = some s ∧
      ∀ (known : Bool) (w : W), (if known then setters.contains name else decide (D.kind w = .object)) = false →
        ¬ (D.kind w = .undef ∨ D.kind w = .null) →
        ceAct D known setters (setCEData D key defined setters m name v).2.last name w =
          if D.toStr w = s then .nothing else .setAttr (D.toStr w) := by
  have hl : getAttr name (setCEData D key defined setters m name v).2.last = some s := by
    simp only [setCEData] at hu ⊢
    rw [hu]
    exact getAttr_setAttr_same _ _ _
  refine ⟨hl, fun known w hp hn => ?_⟩
  unfold ceAct
  simp only [hp, Bool.false_eq_true, ↓reduceIte, hn, hl, Option.some.injEq]
  by_cases e : D.toStr w = s
  · simp [e]
  · simp [e, Ne.symm e]

/-- SetCustomElementData with step 7 read literally (sec-setcustomelementdata step 7): "the value
    this algorithm last set for the attribute" is the last String set by step 7, which a removal
    by step 6 does not reset. `setCEData` instead forgets it on a removal, as the reference
    implementation does (sec-annex-d-elements-full-findings). -/
def setCEDataLiteral (D : DOracle W) (key : String) (defined : Bool) (setters : List String)
    (m : DataMemo) (name : String) (v : W) : DataAct W × DataMemo :=
  let a := ceAct D (defined || m.seen.contains key) setters m.last name v
  (a, { seen := if defined && !m.seen.contains key then key :: m.seen else m.seen,
        last := match a with
          | .setAttr s => setAttr name s m.last
          | _ => m.last })

/-- sec-setcustomelementdata step 7 read literally contradicts ce.data.undefined-primitive and
    ce.data.update: on an element that is not defined, the values `x` (a primitive), null, `x`
    set the attribute, remove it, then leave it absent, although the third value MUST be set as
    an attribute. -/
theorem step7_literal_drops_attr (D : DOracle W) (key name : String) (setters : List String)
    (m : DataMemo) (x n : W) (hk : key ∉ m.seen) (hl : getAttr name m.last = none)
    (hx : D.kind x = .prim) (hn : D.kind n = .null) :
    (setCEDataLiteral D key false setters m name x).1 = .setAttr (D.toStr x) ∧
      (setCEDataLiteral D key false setters (setCEDataLiteral D key false setters m name x).2 name n).1
        = .removeAttr ∧
      (setCEDataLiteral D key false setters
          (setCEDataLiteral D key false setters (setCEDataLiteral D key false setters m name x).2
            name n).2 name x).1 = .nothing := by
  simp [setCEDataLiteral, ceAct, hk, hl, hx, hn, getAttr_setAttr_same]

/-- ce.data.undefined-primitive, ce.data.update: with the reading of step 7 that the model uses (a
    removal by step 6 forgets the String last set), the values `x`, null, `x` on an element that
    is not defined set the attribute, remove it and set it again. -/
theorem data_set_after_remove (D : DOracle W) (key name : String) (setters : List String)
    (m : DataMemo) (x n : W) (hk : key ∉ m.seen) (hl : getAttr name m.last = none)
    (hx : D.kind x = .prim) (hn : D.kind n = .null) :
    (setCEData D key false setters m name x).1 = .setAttr (D.toStr x) ∧
      (setCEData D key false setters (setCEData D key false setters m name x).2 name n).1
        = .removeAttr ∧
      (setCEData D key false setters
          (setCEData D key false setters (setCEData D key false setters m name x).2
            name n).2 name x).1 = .setAttr (D.toStr x) := by
  simp [setCEData, ceAct, hk, hl, hx, hn, getAttr_remAttr_same]

/-- A property of a spread attribute applied to a custom element (ce.data.spread,
    sec-applyspreadattributes steps 6.k to 6.m for a custom element): assigned unchanged when the
    element has a setter with that name, whether or not it is defined; otherwise removed when
    nullish, not applied when a function, and set as a String otherwise (an object included).
    `name` is the key normalized as step 6.i says (lowercased on an element in the HTML namespace),
    and the caller skips a value SameValue to the previous one (step 6.c; undefined before the
    first application). -/
def spreadCE (D : DOracle W) (setters : List String) (name : String) (v : W) : DataAct W :=
  if setters.contains name then .prop v
  else if D.kind v = .undef || D.kind v = .null then .removeAttr
  else if D.kind v = .function then .nothing
  else .setAttr (D.toStr v)

/-- ce.data.spread: whatever the type of the value, a spread property with a setter is assigned
    unchanged; without one, an object becomes an attribute, never a property (unlike
    SetCustomElementData on an element that is not defined, `data_undefined_object`). Restates the
    definition. -/
theorem spread_object_attr (D : DOracle W) (setters : List String) (name : String) (v : W)
    (hs : name ∉ setters) (ho : D.kind v = .object) :
    spreadCE D setters name v = .setAttr (D.toStr v) := by
  simp [spreadCE, hs, ho]

end SvelteElements.CE.Full
