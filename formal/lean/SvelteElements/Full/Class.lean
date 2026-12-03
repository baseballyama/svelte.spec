/-
  Annex D.12 (SvelteElements), custom elements beyond props: the definition of the class
  (DefineComponentElement, sec-definecomponentelement), the shadow root options and the
  constructor (sec-createcustomelementclass steps 1 and 7, ce.class.shadow-*), the `extend` hook
  (step 6, ce.class.extend), the export getters (step 5, ce.class.exports), the upgrade of an
  element created before its class was defined (sec-host-connected step 9,
  ce.lifecycle.upgrade), and the component's own assignments to its props
  (props.reassign.local, ce.reflect.update).

  The host model of `Host.lean` is extended, not changed: an element created before its class
  was defined has own data properties that shadow the accessors of the class (`getPropU`,
  `setPropU`), and the creation microtask performs step 9 of connectedCallback (`createU`). When
  the element has no such own property, `createU` is `create` (`createU_eq_create`), so every
  theorem of `HostProofs.lean` applies.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.HostProofs

namespace SvelteElements.CE.Full

open SvelteElements SvelteElements.CE

variable {V : Type}

/-! ## Shadow root options and the constructor -/

/-- The `mode` of a shadow root ([DOM](https://dom.spec.whatwg.org/#shadowroot-mode)), as
    `attachShadow` receives it (sec-createcustomelementclass step 1.c). -/
inductive ShadowMode where
  | «open»
  | closed
deriving DecidableEq, Repr

/-- The `shadow` property of the custom element configuration (sec-definecomponentelement steps 3
    to 5): absent, the String `"open"`, the String `"none"`, or an object literal whose value has
    the `mode` `m`. -/
inductive ShadowCfg where
  | absent
  | openStr
  | none
  | init (m : ShadowMode)
deriving DecidableEq, Repr

/-- shadowInit of DefineComponentElement (sec-definecomponentelement steps 3 to 5): `{ mode:
    "open" }` by default, empty for `"none"`, the value of the object literal otherwise (only its
    mode is modelled). -/
def shadowInit : ShadowCfg → Option ShadowMode
  | .absent => some .open
  | .openStr => some .open
  | .none => none
  | .init m => some m

/-- What the constructor of the class leaves in [[ShadowRoot]] (sec-createcustomelementclass step
    1.c): a shadow root attached with shadowInit, whose mode is the mode of shadowInit (DOM), or
    none. -/
def ctorShadowRoot (cfg : ShadowCfg) : Option ShadowMode := shadowInit cfg

/-- `element.shadowRoot` ([DOM](https://dom.spec.whatwg.org/#dom-element-shadowroot)): the shadow
    root when its mode is open, null otherwise (ce.class.shadow-init). -/
def publicShadowRoot (r : Option ShadowMode) : Option ShadowMode :=
  match r with
  | some .open => some .open
  | _ => none

/-- Where the hosted instance renders (sec-host-connected step 10, ce.lifecycle.target): the
    shadow root when there is one, the element itself otherwise. -/
inductive Target where
  | shadowRoot (m : ShadowMode)
  | element
deriving DecidableEq, Repr

/-- Step 10 of connectedCallback (sec-host-connected). -/
def target (r : Option ShadowMode) : Target :=
  match r with
  | some m => .shadowRoot m
  | none => .element

/-- ce.class.shadow-default: without `shadow`, or with `shadow: "open"`, the element has an open
    shadow root as soon as it is constructed (the constructor attaches it, before the element is
    connected and before any instance exists), and the instance renders into it. Restates the
    definitions. -/
theorem shadow_default (cfg : ShadowCfg) (h : cfg = .absent ∨ cfg = .openStr) :
    publicShadowRoot (ctorShadowRoot cfg) = some .open ∧
      target (ctorShadowRoot cfg) = .shadowRoot .open := by
  rcases h with h | h <;> subst h <;> exact ⟨rfl, rfl⟩

/-- ce.class.shadow-none, ce.lifecycle.target: with `shadow: "none"`, `element.shadowRoot` is
    null and the instance renders into the element itself. Restates the definitions. -/
theorem shadow_none : publicShadowRoot (ctorShadowRoot .none) = none ∧
    target (ctorShadowRoot .none) = .element := ⟨rfl, rfl⟩

/-- ce.class.shadow-init: with an object literal, the shadow root has the mode of the literal and
    the instance renders into it, also when it is closed and `element.shadowRoot` is therefore
    null. Restates the definitions. -/
theorem shadow_init (m : ShadowMode) :
    target (ctorShadowRoot (.init m)) = .shadowRoot m ∧
      (m = .closed → publicShadowRoot (ctorShadowRoot (.init m)) = none) ∧
      (m = .open → publicShadowRoot (ctorShadowRoot (.init m)) = some .open) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩ <;> subst h <;> rfl

/-! ## Defining the class -/

/-- The exception of `customElements.define` for a name already defined (HTML: a
    `NotSupportedError` DOMException, ce.compile.define-twice). -/
inductive DefineError where
  | notSupported
deriving DecidableEq, Repr

/-- The outcome of evaluating the client module of a custom element component
    (sec-definecomponentelement): the global registry afterwards (tag ↦ class), the `element`
    property of the component (none: undefined), and how many times `extend` was called. -/
structure DefineResult where
  registry : List (String × Nat)
  element : Option Nat
  extendCalls : Nat
deriving DecidableEq, Repr

/-- DefineComponentElement(component) (sec-definecomponentelement): the class created by
    CreateCustomElementClass is `C`; `extend`, when present, maps a class to the class it returns
    (sec-createcustomelementclass step 6). Step 2 (`hmr` and an already defined tag), steps 6 and
    7 (CreateCustomElementClass, `extend` called once, `component.element` set) and step 8
    (`customElements.define`, which throws for a name already defined). A tag is a non-empty
    String (the empty String is implementation-defined, Annex E, and not modelled). -/
def defineComponentElement (hmr : Bool) (tag : Option String) (C : Nat) (extend : Option (Nat → Nat))
    (reg : List (String × Nat)) : Except DefineError DefineResult :=
  if hmr && (match tag with | some t => (getAttr t reg).isSome | none => false) then
    .ok { registry := reg, element := none, extendCalls := 0 }
  else
    let C' := match extend with | some f => f C | none => C
    let calls := if extend.isSome then 1 else 0
    match tag with
    | none => .ok { registry := reg, element := some C', extendCalls := calls }
    | some t =>
      if (getAttr t reg).isSome then .error .notSupported
      else .ok { registry := (t, C') :: reg, element := some C', extendCalls := calls }

/-- ce.compile.define, ce.compile.element, ce.class.extend: with a tag that is not defined yet,
    the registry maps the tag to the `element` property of the component, which is the class
    returned by `extend` (called exactly once) or the class itself. -/
theorem define_defines (hmr : Bool) (t : String) (C : Nat) (extend : Option (Nat → Nat))
    (reg : List (String × Nat)) (hfree : getAttr t reg = none) :
    ∃ r, defineComponentElement hmr (some t) C extend reg = .ok r ∧
      getAttr t r.registry = r.element ∧
      r.element = some (match extend with | some f => f C | none => C) ∧
      r.extendCalls = (if extend.isSome then 1 else 0) := by
  refine ⟨{ registry := (t, match extend with | some f => f C | none => C) :: reg,
            element := some (match extend with | some f => f C | none => C),
            extendCalls := if extend.isSome then 1 else 0 }, ?_, ?_, rfl, rfl⟩
  · unfold defineComponentElement
    simp [hfree]
  · simp [getAttr]

/-- ce.compile.define-twice: without `hmr`, a tag that is already defined makes the evaluation of
    the module throw the exception of `customElements.define`. -/
theorem define_twice (t : String) (C : Nat) (extend : Option (Nat → Nat))
    (reg : List (String × Nat)) (hdef : (getAttr t reg).isSome = true) :
    defineComponentElement false (some t) C extend reg = .error .notSupported := by
  unfold defineComponentElement
  simp [hdef]

/-- ce.compile.define-hmr: with `hmr`, a tag that is already defined leaves the registry as it is,
    nothing is thrown, `extend` is not called and the component has no `element` property. -/
theorem define_hmr (t : String) (C : Nat) (extend : Option (Nat → Nat))
    (reg : List (String × Nat)) (hdef : (getAttr t reg).isSome = true) :
    defineComponentElement true (some t) C extend reg =
      .ok { registry := reg, element := none, extendCalls := 0 } := by
  unfold defineComponentElement
  simp [hdef]

/-- ce.compile.no-define: without a tag, no custom element is defined, and the component still
    has its class as `element`. -/
theorem define_no_tag (hmr : Bool) (C : Nat) (extend : Option (Nat → Nat))
    (reg : List (String × Nat)) :
    ∃ r, defineComponentElement hmr none C extend reg = .ok r ∧ r.registry = reg ∧
      r.element = some (match extend with | some f => f C | none => C) := by
  refine ⟨{ registry := reg, element := some (match extend with | some f => f C | none => C),
            extendCalls := if extend.isSome then 1 else 0 }, ?_, rfl, rfl⟩
  unfold defineComponentElement
  simp

/-! ## Exports -/

/-- The getter of an export name on the element (sec-createcustomelementclass step 5.b,
    ce.class.exports): the export of the hosted instance, undefined without one. The value of the
    export `name` of the instance of generation `g` is `ex g name` (the export values of an
    instance are a parameter). -/
def exportGet (O : Oracle V) (ex : Nat → String → V) (h : Host V) (name : String) : V :=
  match h.inst with
  | some i => ex i.gen name
  | none => O.undefined

/-- ce.class.exports: before any instance exists an export reads undefined. -/
theorem export_before (O : Oracle V) (ex : Nat → String → V) (name : String) :
    exportGet O ex (Host.new : Host V) name = O.undefined := rfl

/-- ce.class.exports: once the instance of an element that stays disconnected is destroyed, its
    exports read undefined. -/
theorem export_after_destroy (C : Comp V) (O : Oracle V) (ex : Nat → String → V) (h : Host V)
    (i : Inst V) (hi : h.inst = some i) (hq : h.queue = []) (name : String) :
    ∃ h', settle C O (disconnect h) = .ok h' ∧ exportGet O ex h' name = O.undefined := by
  obtain ⟨h', hs, hn⟩ := disconnect_destroys C O h i hi hq
  exact ⟨h', hs, by simp [exportGet, hn]⟩

/-- ce.class.exports, ce.lifecycle.reconnect: connecting an element without an instance gives it,
    when the microtasks run, a new instance whose exports the getters return. -/
theorem export_after_create (C : Comp V) (O : Oracle V) (ex : Nat → String → V) (h h' : Host V)
    (hi : h.inst = none) (hq : h.queue = []) (hs : settle C O (connect h) = .ok h')
    (name : String) : exportGet O ex h' name = ex h.nextGen name := by
  obtain ⟨i', hi', hg, _⟩ := reconnect_creates C O h h' hi hq hs
  simp [exportGet, hi', hg]

/-! ## Upgrade -/

/-- Step 9 of connectedCallback (sec-host-connected, ce.lifecycle.upgrade): for each record of the
    definition without a stored value, an own property of the element that is not undefined (set
    before the class was defined) becomes the stored value, unconverted, and is deleted. -/
def adopt (O : Oracle V) : List PropDef → Host V → Host V
  | [], h => h
  | d :: ds, h =>
    match getAttr d.name h.data, getAttr d.name h.own with
    | none, some v =>
      if O.isUndefined v then adopt O ds h
      else adopt O ds { h with data := setAttr d.name v h.data, own := remAttr d.name h.own }
    | _, _ => adopt O ds h

/-- The creation microtask of connectedCallback with step 9 (sec-host-connected steps 4 to 15):
    `create` of `Host.lean`, with the own properties adopted after the attributes are read. -/
def createU (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  if h.connected && h.inst.isNone then do
    let ds ← initialData C O h.attrs h.data
    let h := adopt O C.defs { h with data := ds }
    let h := { h with inst := some (Inst.mk' C O h.nextGen h.data), nextGen := h.nextGen + 1 }
    let h ← reflect C O h
    pure (schedule h)
  else pure h

/-- Run one pending microtask, with step 9 in the creation (sec-custom-element-lifecycle). -/
def runTaskU (C : Comp V) (O : Oracle V) (h : Host V) : Task → Except V (Host V)
  | .create => createU C O h
  | .destroy => pure (destroy h)
  | .flush => flush C O h

/-- Run pending microtasks in order, at most `k` of them (as `drain`, with `runTaskU`;
    sec-custom-element-lifecycle). -/
def drainU (C : Comp V) (O : Oracle V) : Nat → Host V → Except V (Host V)
  | 0, h => pure h
  | k + 1, h =>
    match h.queue with
    | [] => pure h
    | t :: ts => do
      let h' ← runTaskU C O { h with queue := ts } t
      drainU C O k h'

/-- Let every pending microtask run (as `settle`, with step 9 of sec-host-connected in the
    creation; sec-custom-element-lifecycle). -/
def settleU (C : Comp V) (O : Oracle V) (h : Host V) : Except V (Host V) :=
  drainU C O (2 * h.queue.length + 2) h

/-- `element[name]` read by a program when the element may have own data properties
    (ce.lifecycle.upgrade): an own property shadows the accessor of the class. -/
def getPropU (C : Comp V) (O : Oracle V) (h : Host V) (name : String) : V :=
  match getAttr name h.own with
  | some v => v
  | none => getProp C O h name

/-- `element[name] = v` by a program when the element may have own data properties
    (ce.lifecycle.upgrade, sec-setinstanceprop): an own property is assigned (ordinary [[Set]] on a
    data property), the accessor otherwise. -/
def setPropU (C : Comp V) (O : Oracle V) (h : Host V) (name : String) (v : V) :
    Except V (Host V) :=
  if (getAttr name h.own).isSome then pure { h with own := setAttr name v h.own }
  else setProp C O h name v

/-- The attribute callbacks of the upgrade (HTML: attributeChangedCallback is called for each
    observed attribute that the element has when it is upgraded, sec-host-attribute-changed). -/
def upgradeAttrs (C : Comp V) (O : Oracle V) : Host V → List (String × String) → Except V (Host V)
  | h, [] => pure h
  | h, (a, s) :: as =>
    if (observed C.defs).contains a then do
      let h ← attributeChanged C O h a (some s)
      upgradeAttrs C O h as
    else upgradeAttrs C O h as

/-- An element created before its class was defined, then upgraded (HTML: the constructor runs,
    attributeChangedCallback for its observed attributes, then connectedCallback when it is
    connected): its attributes `attrs` (lowercase names), the own properties `own` that the
    program set on it, and whether it is connected (ce.lifecycle.upgrade, ce.attr.change-before). -/
def upgrade (C : Comp V) (O : Oracle V) (attrs : List (String × String)) (own : List (String × V))
    (connected : Bool) : Except V (Host V) := do
  let h ← upgradeAttrs C O { (Host.new : Host V) with attrs := attrs, own := own } attrs
  pure (if connected then connect h else h)

theorem adopt_noop (O : Oracle V) :
    ∀ (ds : List PropDef) (h : Host V), (∀ d ∈ ds, getAttr d.name h.own = none) → adopt O ds h = h
  | [], _, _ => rfl
  | d :: ds, h, hn => by
    unfold adopt
    have h1 := hn d (by simp)
    have h2 : ∀ e ∈ ds, getAttr e.name h.own = none := fun e he => hn e (by simp [he])
    rw [h1]
    cases getAttr d.name h.data <;> exact adopt_noop O ds h h2

/-- The model of upgrades is a conservative extension: for an element without own properties
    named like a prop (every element created after its class was defined, and every element
    after its first creation), the creation microtask is `create` of `Host.lean`. -/
theorem createU_eq_create (C : Comp V) (O : Oracle V) (h : Host V)
    (hn : ∀ d ∈ C.defs, getAttr d.name h.own = none) : createU C O h = create C O h := by
  unfold createU create
  split
  · congr 1
    funext ds
    have e : adopt O C.defs { h with data := ds } = { h with data := ds } :=
      adopt_noop O C.defs _ (by simpa using hn)
    simp only [e]
  · rfl

theorem adopt_frame (O : Oracle V) :
    ∀ (ds : List PropDef) (h : Host V),
      (adopt O ds h).attrs = h.attrs ∧ (adopt O ds h).inst = h.inst ∧
        (adopt O ds h).connected = h.connected ∧ (adopt O ds h).queue = h.queue ∧
        (adopt O ds h).nextGen = h.nextGen
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | d :: ds, h => by
    unfold adopt
    split
    · split
      · exact adopt_frame O ds h
      · exact adopt_frame O ds _
    · exact adopt_frame O ds h

theorem adopt_keeps (O : Oracle V) (k : String) :
    ∀ (ds : List PropDef) (h : Host V) (v : V), getAttr k h.data = some v →
      getAttr k (adopt O ds h).data = some v ∧ getAttr k (adopt O ds h).own = getAttr k h.own
  | [], _, _, hk => ⟨hk, rfl⟩
  | d :: ds, h, v, hk => by
    unfold adopt
    split
    · rename_i w hd ho
      split
      · exact adopt_keeps O k ds h v hk
      · have hne : k ≠ d.name := by intro e; rw [e] at hk; rw [hk] at hd; cases hd
        obtain ⟨r1, r2⟩ := adopt_keeps O k ds
          { h with data := setAttr d.name w h.data, own := remAttr d.name h.own } v
          ((getAttr_setAttr_ne _ hne _).trans hk)
        refine ⟨r1, ?_⟩
        rw [r2]; exact getAttr_remAttr_ne hne _
    · exact adopt_keeps O k ds h v hk

theorem adopt_absent (O : Oracle V) (k : String) :
    ∀ (ds : List PropDef) (h : Host V), (∀ d ∈ ds, d.name ≠ k) →
      getAttr k (adopt O ds h).data = getAttr k h.data ∧ getAttr k (adopt O ds h).own = getAttr k h.own
  | [], _, _ => ⟨rfl, rfl⟩
  | d :: ds, h, hn => by
    have hne : k ≠ d.name := fun e => hn d (by simp) e.symm
    have hn' : ∀ e ∈ ds, e.name ≠ k := fun e he => hn e (by simp [he])
    unfold adopt
    split
    · split
      · exact adopt_absent O k ds h hn'
      · obtain ⟨r1, r2⟩ := adopt_absent O k ds _ hn'
        rw [r1, r2]
        exact ⟨getAttr_setAttr_ne _ hne _, getAttr_remAttr_ne hne _⟩
    · exact adopt_absent O k ds h hn'

/-- Step 9 for one record: a prop without stored value and with an own property that is not
    undefined gets that value and loses the own property, whatever the other records do, provided
    the names of the definition are distinct. -/
theorem adopt_takes (O : Oracle V) (n : String) (v : V) (hv : O.isUndefined v = false) :
    ∀ (ds : List PropDef) (h : Host V), (ds.map PropDef.name).Nodup → (∃ d ∈ ds, d.name = n) →
      getAttr n h.data = none → getAttr n h.own = some v →
      getAttr n (adopt O ds h).data = some v ∧ getAttr n (adopt O ds h).own = none
  | [], _, _, ⟨_, hd, _⟩, _, _ => by simp at hd
  | d :: ds, h, hnd, ⟨e, he, hen⟩, hdata, hown => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold adopt
    by_cases hdn : d.name = n
    · subst hdn
      rw [hdata, hown]
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hn' : ∀ x ∈ ds, x.name ≠ d.name := by
        intro x hx e2; exact hnd.1 (List.mem_map.mpr ⟨x, hx, e2⟩)
      obtain ⟨r1, r2⟩ := adopt_absent O d.name ds _ hn'
      rw [r1, r2]
      simp [getAttr_setAttr_same, getAttr_remAttr_same]
    · have hne : n ≠ d.name := fun x => hdn x.symm
      have hex : ∃ x ∈ ds, x.name = n := by
        rcases List.mem_cons.mp he with h1 | h1
        · subst h1; exact absurd hen hdn
        · exact ⟨e, h1, hen⟩
      split
      · split
        · exact adopt_takes O n v hv ds h hnd.2 hex hdata hown
        · apply adopt_takes O n v hv ds _ hnd.2 hex
          · exact (getAttr_setAttr_ne _ hne _).trans hdata
          · exact (getAttr_remAttr_ne hne _).trans hown
      · exact adopt_takes O n v hv ds h hnd.2 hex hdata hown

theorem initialData_absent (C : Comp V) (O : Oracle V) (k : String) :
    ∀ (as : List (String × String)) (ds ds' : List (String × V)),
      initialData C O as ds = .ok ds' → (∀ p ∈ as, propNameForAttr C.defs p.1 ≠ k) →
      getAttr k ds' = getAttr k ds
  | [], ds, ds', h, _ => by
    simp only [initialData, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | (a, s) :: as, ds, ds', h, hn => by
    have hn' : ∀ p ∈ as, propNameForAttr C.defs p.1 ≠ k := fun p hp => hn p (by simp [hp])
    have ha : propNameForAttr C.defs a ≠ k := hn (a, s) (by simp)
    unfold initialData at h
    dsimp only at h
    split at h
    · exact initialData_absent C O k as ds ds' h hn'
    · obtain ⟨w, _, h2⟩ := except_bind_ok h
      rw [initialData_absent C O k as _ ds' h2 hn', getAttr_setAttr_ne _ (fun e => ha e.symm)]

theorem reflect_own (C : Comp V) (O : Oracle V) (h h' : Host V) (hr : reflect C O h = .ok h') :
    h'.own = h.own := by
  unfold reflect at hr
  split at hr
  · simp only [pure, Except.pure, Except.ok.injEq] at hr
    rw [← hr]
  · obtain ⟨⟨as, ds⟩, _, h2⟩ := except_bind_ok hr
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    rw [← h2]

/-- ce.lifecycle.upgrade: when the creation microtask runs for an element that has an own
    property for a prop of the definition (set before its class was defined) whose value is not
    undefined, no stored value for that prop and no attribute that provides it, the instance is
    created with that value as the prop, unconverted, and the own property is removed, so that
    later reads and assignments go through the accessor of the class. -/
theorem upgrade_own_property (C : Comp V) (O : Oracle V) (h h' : Host V) (d : PropDef)
    (hd : d ∈ C.defs) (hnd : (C.defs.map PropDef.name).Nodup) (v : V)
    (hv : O.isUndefined v = false) (hconn : h.connected = true) (hi : h.inst = none)
    (hdata : getAttr d.name h.data = none) (hown : getAttr d.name h.own = some v)
    (hattrs : ∀ p ∈ h.attrs, propNameForAttr C.defs p.1 ≠ d.name)
    (hc : createU C O h = .ok h') :
    ∃ i, h'.inst = some i ∧ getAttr d.name i.props = some v ∧ getAttr d.name h'.own = none ∧
      (∀ w, setPropU C O h' d.name w = setProp C O h' d.name w) ∧
      getPropU C O h' d.name = getProp C O h' d.name := by
  unfold createU at hc
  have hcond : (h.connected && h.inst.isNone) = true := by simp [hconn, hi]
  simp only [hcond, ↓reduceIte] at hc
  obtain ⟨ds, hds, hc⟩ := except_bind_ok hc
  obtain ⟨h2, hr, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hds' : getAttr d.name ds = none := by
    rw [initialData_absent C O d.name h.attrs h.data ds hds hattrs]; exact hdata
  obtain ⟨a1, a2⟩ := adopt_takes O d.name v hv C.defs { h with data := ds } hnd ⟨d, hd, rfl⟩
    hds' hown
  obtain ⟨_, _, _, _, hrj⟩ := reflect_inst C O _ _ hr
  obtain ⟨i2, hi2, q1, _, _, _⟩ := hrj _ rfl
  have hr_own : h2.own = (adopt O C.defs { h with data := ds }).own := by
    have := reflect_own C O _ _ hr
    exact this
  have hinst : h'.inst = some i2 := by rw [← hc, schedule_inst, hi2]
  have hown' : h'.own = h2.own := by rw [← hc]; unfold schedule; split <;> rfl
  have hown2 : getAttr d.name h'.own = none := by rw [hown', hr_own]; exact a2
  refine ⟨i2, hinst, ?_, hown2, ?_, ?_⟩
  · rw [q1]; simp only [Inst.mk']; exact a1
  · intro w; unfold setPropU; simp [hown2]
  · unfold getPropU; simp [hown2]

theorem attributeChanged_noinst (C : Comp V) (O : Oracle V) (h h' : Host V) (a : String)
    (x : Option String) (hi : h.inst = none) (hc : attributeChanged C O h a x = .ok h') :
    ∃ v, h' = { h with data := setAttr (propNameForAttr C.defs a) v h.data } := by
  unfold attributeChanged at hc
  obtain ⟨v, _, hc⟩ := except_bind_ok hc
  dsimp only at hc
  rw [hi] at hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  rw [hi]
  exact ⟨v, hc.symm⟩

theorem upgradeAttrs_noinst (C : Comp V) (O : Oracle V) :
    ∀ (as : List (String × String)) (h h' : Host V), h.inst = none →
      upgradeAttrs C O h as = .ok h' →
      h'.own = h.own ∧ h'.inst = none ∧ h'.attrs = h.attrs ∧
      (∀ k, (getAttr k h.data).isSome = true → (getAttr k h'.data).isSome = true) ∧
      ∀ p ∈ as, (observed C.defs).contains p.1 = true →
        (getAttr (propNameForAttr C.defs p.1) h'.data).isSome = true
  | [], h, h', hi, hu => by
    simp only [upgradeAttrs, pure, Except.pure, Except.ok.injEq] at hu
    subst hu
    exact ⟨rfl, hi, rfl, fun _ x => x, fun _ hp => by simp at hp⟩
  | (a, s) :: as, h, h', hi, hu => by
    by_cases hobs : (observed C.defs).contains a = true
    · simp only [upgradeAttrs, hobs, ↓reduceIte] at hu
      obtain ⟨h1, hc, hu⟩ := except_bind_ok hu
      obtain ⟨v, rfl⟩ := attributeChanged_noinst C O h h1 a (some s) hi hc
      obtain ⟨r1, r2, r3, r4, r5⟩ := upgradeAttrs_noinst C O as _ h' (by exact hi) hu
      refine ⟨r1, r2, r3, fun k hk => r4 k ?_, fun p hp hpo => ?_⟩
      · by_cases e : k = propNameForAttr C.defs a
        · rw [e]; exact (by rw [getAttr_setAttr_same]; rfl)
        · exact (getAttr_setAttr_ne _ e _).symm ▸ hk
      · rcases List.mem_cons.mp hp with e | e
        · subst e; exact r4 _ (by show (getAttr _ (setAttr _ v h.data)).isSome = true
                                  rw [getAttr_setAttr_same]; rfl)
        · exact r5 p e hpo
    · simp only [upgradeAttrs, hobs, Bool.false_eq_true, ↓reduceIte] at hu
      obtain ⟨r1, r2, r3, r4, r5⟩ := upgradeAttrs_noinst C O as h h' hi hu
      refine ⟨r1, r2, r3, r4, fun p hp hpo => ?_⟩
      rcases List.mem_cons.mp hp with e | e
      · subst e; exact absurd hpo hobs
      · exact r5 p e hpo

/-- ce.lifecycle.upgrade (second sentence): when an observed attribute that the element had
    when it was upgraded provides a value for a prop, that converted value is stored by
    attributeChangedCallback and is the initial value of the prop; step 9 then leaves the own
    property of that name in place (it keeps shadowing the accessor, see the NOTE of
    sec-host-connected), whichever of the attribute and the property was written last. -/
theorem upgrade_attribute_wins (C : Comp V) (O : Oracle V) (attrs : List (String × String))
    (own : List (String × V)) (h h' : Host V) (a s : String) (hmem : (a, s) ∈ attrs)
    (hobs : (observed C.defs).contains a = true) (hu : upgrade C O attrs own true = .ok h)
    (hc : createU C O h = .ok h') :
    ∃ i w, h'.inst = some i ∧ getAttr (propNameForAttr C.defs a) h.data = some w ∧
      getAttr (propNameForAttr C.defs a) i.props = some w ∧
      getAttr (propNameForAttr C.defs a) h'.own = getAttr (propNameForAttr C.defs a) own := by
  unfold upgrade at hu
  obtain ⟨h0, hu0, hu⟩ := except_bind_ok hu
  simp only [pure, Except.pure, Except.ok.injEq, ↓reduceIte] at hu
  obtain ⟨r1, r2, r3, _, r5⟩ := upgradeAttrs_noinst C O attrs _ h0 rfl hu0
  have hd := r5 (a, s) hmem hobs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
  have hconn : h.connected = true := by rw [← hu]; unfold connect; simp only; split <;> rfl
  have hhi : h.inst = none := by rw [← hu]; unfold connect; simp only; split <;> simp [r2]
  have hdata : h.data = h0.data := by rw [← hu]; unfold connect; simp only; split <;> rfl
  have hown : h.own = own := by
    rw [← hu]; unfold connect; simp only; split <;> (simp only; rw [r1])
  have hattrs : h.attrs = attrs := by
    rw [← hu]; unfold connect; simp only; split <;> (simp only; rw [r3])
  unfold createU at hc
  have hcond : (h.connected && h.inst.isNone) = true := by simp [hconn, hhi]
  simp only [hcond, ↓reduceIte] at hc
  obtain ⟨ds, hds, hc⟩ := except_bind_ok hc
  obtain ⟨h2, hr, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hw' : getAttr (propNameForAttr C.defs a) h.data = some w := by rw [hdata]; exact hw
  have hds' := initialData_keeps C O _ w h.attrs h.data ds hds hw'
  obtain ⟨a1, a2⟩ := adopt_keeps O (propNameForAttr C.defs a) C.defs { h with data := ds } w hds'
  obtain ⟨_, _, _, _, hrj⟩ := reflect_inst C O _ _ hr
  obtain ⟨i2, hi2, q1, _, _, _⟩ := hrj _ rfl
  have hr_own : h2.own = (adopt O C.defs { h with data := ds }).own := by
    have := reflect_own C O _ _ hr
    exact this
  have hown' : h'.own = h2.own := by rw [← hc]; unfold schedule; split <;> rfl
  refine ⟨i2, w, by rw [← hc, schedule_inst, hi2], hw', ?_, ?_⟩
  · rw [q1]; simp only [Inst.mk']; exact a1
  · rw [hown', hr_own, a2]; simp only; rw [hown]

end SvelteElements.CE.Full
