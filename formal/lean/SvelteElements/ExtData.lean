/-
  Annex D.12 (SvelteElements), area "ext": custom element data in templates composed with the host
  model, for a custom element that is itself a Svelte custom element component
  (sec-setcustomelementdata, sec-custom-element-class, ce.lifecycle.upgrade).

  `Full/Data.lean` decides what SetCustomElementData does to an element (assign a property, set or
  remove an attribute); `Host.lean` and `Full/Class.lean` say what a host does with a property
  assignment, an attribute and an upgrade. Composed, for an attribute of the template named like a
  prop of the component:

  * when the class is defined, the action (`applyAct`) assigns the value through the accessor of
    the class (HostPropSet), unchanged (`data_defined`);
  * when it is not defined yet, the action leaves an attribute or an own property on the element
    (`actElem`), which the upgrade of `Full/Class.lean` takes as its input (`dataUpgrade`): an
    object value becomes an own property of the element, which the upgrade adopts as the initial value of the prop, unconverted (`data_object_before_define`);
  * when it is not defined yet, a primitive value becomes an attribute, which the upgrade passes
    to attributeChangedCallback: the prop starts with the attribute value converted by
    ConvertHostValue(d, ToString(value), toProp), so that a Number given to a prop without a type
    reaches the component as a String (`data_primitive_before_define`).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.ExtComposeProofs
import SvelteElements.Full.Data

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- SetterNames(el) (sec-setternames) of an element of a Svelte custom element class: the props of
    the definition, whose accessors have a setter (sec-createcustomelementclass step 4); export
    getters have none (step 5.b). -/
def svelteSetters (C : Comp V) : List String := C.defs.map PropDef.name

/-- The element operation that an action of SetCustomElementData performs on a host
    (sec-setcustomelementdata steps 4 to 7): a property assignment (on a defined Svelte custom
    element, through the accessor of the class, HostPropSet, `setPropU`), `setAttribute`,
    `removeAttribute`, or nothing. -/
def applyAct (C : Comp V) (O : Oracle V) (h : Host V) (name : String) :
    DataAct V → Except V (Host V)
  | .prop w => setPropU C O h name w
  | .setAttr s => setAttribute C O h name s
  | .removeAttr => removeAttribute C O h name
  | .nothing => pure h

/-- The attributes and own properties that an action of SetCustomElementData leaves on a new
    element whose class is not defined yet (sec-setcustomelementdata steps 4 to 7): a property
    assignment on an element without the accessor creates an own data property (ECMAScript
    OrdinarySet, an external standard), `setAttribute` an attribute, and a removal or nothing
    leaves neither. -/
def actElem (name : String) : DataAct V → List (String × String) × List (String × V)
  | .prop w => ([], [(name, w)])
  | .setAttr s => ([(name, s)], [])
  | _ => ([], [])

/-- SetCustomElementData on an element whose class is not defined yet, then the definition of the
    class while the element is connected (ce.lifecycle.upgrade): the upgrade of `Full/Class.lean`
    from what the action left on the element (`actElem`). -/
def dataUpgrade (C : Comp V) (O : Oracle V) (D : DOracle V) (key : String) (setters : List String)
    (m : DataMemo) (name : String) (v : V) : Except V (Host V) :=
  let a := (setCEData D key false setters m name v).1
  upgrade C O (actElem name a).1 (actElem name a).2 true

/-- ce.data.setter, ce.data.case with ce.prop.set-sync and ce.prop.set-before: on a defined Svelte
    custom element, a template attribute named like a prop of its definition is assigned to the
    property, unchanged, so it reaches the host through HostPropSet (`setProp`), with or without
    an instance (when no own property shadows the accessor). -/
theorem data_defined (C : Comp V) (O : Oracle V) (D : DOracle V) (key : String) (m : DataMemo)
    (d : PropDef) (hd : d ∈ C.defs) (v : V) (h : Host V) (ho : getAttr d.name h.own = none) :
    (setCEData D key true (svelteSetters C) m d.name v).1 = .prop v ∧
      applyAct C O h d.name (setCEData D key true (svelteSetters C) m d.name v).1 =
        setProp C O h d.name v := by
  have hs : d.name ∈ svelteSetters C := List.mem_map.mpr ⟨d, hd, rfl⟩
  have ha : (setCEData D key true (svelteSetters C) m d.name v).1 = .prop v := by
    simp [setCEData, ceAct, hs]
  refine ⟨ha, ?_⟩
  rw [ha]; simp [applyAct, setPropU, ho]

/-- ce.data.undefined-object with ce.lifecycle.upgrade: when the element is not defined yet (and
    its key was never found defined), an object value of a template attribute named like a prop is
    assigned as a property, which is an own data property of the element; when the class is then
    defined and the element is connected, the creation microtask takes it as the initial value of
    the prop, unconverted, and removes the own property, so later assignments by the template go
    through the accessor. -/
theorem data_object_before_define (C : Comp V) (O : Oracle V) (D : DOracle V) (key : String)
    (m : DataMemo) (hseen : m.seen.contains key = false) (setters : List String) (d : PropDef)
    (hd : d ∈ C.defs) (hnd : (C.defs.map PropDef.name).Nodup) (v : V)
    (hk : D.kind v = .object) (hv : O.isUndefined v = false) (h h' : Host V)
    (hu : dataUpgrade C O D key setters m d.name v = .ok h) (hc : createU C O h = .ok h') :
    (setCEData D key false setters m d.name v).1 = .prop v ∧
      ∃ i, h'.inst = some i ∧ getAttr d.name i.props = some v ∧ getAttr d.name h'.own = none ∧
        ∀ w, setPropU C O h' d.name w = setProp C O h' d.name w := by
  have hseen' : key ∉ m.seen := by simpa using hseen
  have ha : (setCEData D key false setters m d.name v).1 = .prop v := by
    simp [setCEData, ceAct, hseen', hk]
  refine ⟨ha, ?_⟩
  simp only [dataUpgrade, ha, actElem] at hu
  simp only [upgrade, upgradeAttrs, bind, Except.bind, pure, Except.pure, ↓reduceIte,
    Except.ok.injEq] at hu
  subst hu
  obtain ⟨i, hi, hp, ho, hset, _⟩ := upgrade_own_property C O _ h' d hd hnd v hv
    (by simp [connect, Host.new]) (by simp [connect, Host.new])
    (by simp [connect, Host.new, getAttr]) (by simp [connect, Host.new, getAttr])
    (by simp [connect, Host.new]) hc
  exact ⟨i, hi, hp, ho, hset⟩

/-- ce.data.undefined-primitive with ce.lifecycle.upgrade and ce.attr.type-string,
    ce.attr.type-number, ce.attr.type-boolean: when the element is not defined yet, a primitive
    value (not undefined or null) of a template attribute named like a prop (whose attribute name is
    its own name) becomes the attribute ToString(value); when the class is then defined and the
    element connected, the prop starts with that String converted by ConvertHostValue(d, s,
    toProp), not with the value: for example a Number reaches a prop without a type as a String. -/
theorem data_primitive_before_define (C : Comp V) (O : Oracle V) (D : DOracle V) (key : String)
    (m : DataMemo) (hseen : m.seen.contains key = false) (setters : List String) (d : PropDef)
    (v : V) (hk : D.kind v = .prim) (hlast : getAttr d.name m.last = none)
    (hobs : (observed C.defs).contains d.name = true) (hpn : propNameForAttr C.defs d.name = d.name)
    (w : V) (hw : toProp O (defOf C.defs d.name) (some (D.toStr v)) = .ok w) (h h' : Host V)
    (hu : dataUpgrade C O D key setters m d.name v = .ok h) (hc : createU C O h = .ok h') :
    (setCEData D key false setters m d.name v).1 = .setAttr (D.toStr v) ∧
      ∃ i, h'.inst = some i ∧ getAttr d.name i.props = some w := by
  have hseen' : key ∉ m.seen := by simpa using hseen
  have ha : (setCEData D key false setters m d.name v).1 = .setAttr (D.toStr v) := by
    simp [setCEData, ceAct, hseen', hk, hlast]
  refine ⟨ha, ?_⟩
  simp only [dataUpgrade, ha, actElem] at hu
  obtain ⟨i, w', hi, hdat, hp, _⟩ :=
    upgrade_attribute_wins C O [(d.name, D.toStr v)] [] h h' d.name (D.toStr v) (by simp) hobs hu hc
  rw [hpn] at hdat hp
  refine ⟨i, hi, ?_⟩
  -- the stored value is the converted attribute value
  have hw' : w' = w := by
    simp only [upgrade, upgradeAttrs, hobs, ↓reduceIte, attributeChanged, hpn, hw, bind,
      Except.bind, pure, Except.pure, Except.ok.injEq, Host.new] at hu
    rw [← hu] at hdat
    simp [connect, getAttr_setAttr_same] at hdat
    exact hdat.symm
  rw [hp, hw']

end SvelteElements.CE.Ext
