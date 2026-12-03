/-
  Annex D.12 (SvelteElements), area "ext": the members added by the `extend` function of a custom
  element configuration (ce.class.extend, sec-createcustomelementclass step 6) and the construction
  of an element of the class it returns.

  The class C of CreateCustomElementClass has, on its prototype, the lifecycle callbacks, the
  event listener methods, an accessor for each prop of the definition and a getter for each export
  (steps 3 to 5). `extend(C)` returns a class D that extends C (in the usual case) with its own
  prototype members, static members and instance fields. Property lookup on an element follows
  [ECMA-262 OrdinaryGet](https://tc39.es/ecma262/#sec-ordinaryget): own properties (the instance
  fields of D, and own properties set by a program), then D.prototype, C.prototype and
  HTMLElement.prototype. Construction follows
  [ECMA-262 class constructors](https://tc39.es/ecma262/#sec-runtime-semantics-classdefinitionevaluation):
  D's constructor calls `super()`, which runs C's constructor, which calls the `attachShadow` found
  on the element (sec-createcustomelementclass step 1.c), and D's instance fields are initialized
  after `super()` returns.

  The theorems: a member added by D is found on every element in every state of the host model,
  with or without an instance (`extend_member`); a prop that D does not redefine keeps the
  accessors of the host model (`extend_prop_get`, `extend_prop_set`); an `attachShadow` defined by
  D is the one the constructor calls, once, before the fields of D exist (`extend_attach_shadow`);
  and static members are looked up on D, then C (`extend_static`).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.ExtComposeProofs

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- A property found on an element of the class (sec-createcustomelementclass): an accessor of a
    prop of the definition (HostPropGet and HostPropSet, steps 4), the getter of an export (step
    5.b), a method of C (step 3), a member defined by the code of `extend` (identified by a number),
    a member of `HTMLElement.prototype`, or an own data property. -/
inductive Member (V : Type) where
  | prop (name : String)
  | export (name : String)
  | method (name : String)
  | user (id : Nat)
  | html (name : String)
  | own (v : V)

/-- The prototype members of the class C (sec-createcustomelementclass steps 3 to 5): the
    lifecycle callbacks and the event listener methods, an accessor for each prop of the definition
    and a getter for each export name. -/
def protoC (defs : List PropDef) (exports : List String) : List (String × Member V) :=
  (["connectedCallback", "disconnectedCallback", "attributeChangedCallback", "addEventListener",
    "removeEventListener"].map fun n => (n, .method n)) ++
  defs.map (fun d => (d.name, .prop d.name)) ++ exports.map (fun e => (e, .export e))

/-- The class returned by `extend` (ce.class.extend): its instance fields, its prototype members
    and its static members, each a member defined by user code. -/
structure Ext where
  fields : List (String × Nat)
  proto : List (String × Nat)
  statics : List (String × Nat)

/-- The class `extend(C)` when the configuration has no `extend` (sec-createcustomelementclass
    step 6: C itself). -/
def Ext.none : Ext := { fields := [], proto := [], statics := [] }

/-- The value of `element[name]` ([ECMA-262 OrdinaryGet](https://tc39.es/ecma262/#sec-ordinaryget))
    on an element of the class D = extend(C): the own properties (the fields of D, initialized at
    the construction, then own properties set by the program, `h.own`), then D.prototype,
    C.prototype, and the members `html` of HTMLElement.prototype. -/
def lookup (defs : List PropDef) (exports : List String) (html : List String) (D : Ext)
    (h : Host V) (name : String) : Option (Member V) :=
  match getAttr name h.own with
  | some v => some (.own v)
  | none =>
    match D.fields.lookup name with
    | some i => some (.user i)
    | none =>
      match D.proto.lookup name with
      | some i => some (.user i)
      | none =>
        match (protoC defs exports).lookup name with
        | some m => some m
        | none => if html.contains name then some (.html name) else none

/-- A read `element[name]` on an element of D for a prop name (sec-hostpropget): the accessor of C
    when lookup finds it, an own property, or a member of D (`none`: user code decides). -/
def getX (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext) (h : Host V)
    (name : String) : Option V :=
  match lookup C.defs exports html D h name with
  | some (.prop n) => some (getProp C O h n)
  | some (.own v) => some v
  | _ => none

/-- A write `element[name] = v` on an element of D for a prop name (sec-hostpropset): through the
    accessor of C when lookup finds it, an own data property, or a member of D (`none`). -/
def setX (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext) (h : Host V)
    (name : String) (v : V) : Option (Except V (Host V)) :=
  match lookup C.defs exports html D h name with
  | some (.prop n) => some (setProp C O h n v)
  | some (.own _) => some (pure { h with own := setAttr name v h.own })
  | _ => none

/-- An event of the construction of an element of D (sec-createcustomelementclass step 1): the
    HTMLElement constructor, a call of `attachShadow` (the one of HTMLElement or a member of D),
    the initialization of a field of D. -/
inductive CtorEv where
  | htmlCtor
  | attachShadow (byUser : Option Nat) (m : ShadowMode)
  | field (name : String)
deriving DecidableEq, Repr

/-- The construction of an element of D (the custom element constructor or upgrade steps of HTML
    call it): D's constructor calls `super()`, which runs C's constructor (step 1.a: the
    HTMLElement constructor; step 1.c: `host.attachShadow(shadowInit)` found by lookup on the
    element, that is D.prototype before HTMLElement.prototype), and then D's fields are
    initialized ([ECMA-262](https://tc39.es/ecma262/#sec-initializeinstanceelements)). -/
def construct (D : Ext) (cfg : ShadowCfg) : List CtorEv :=
  [.htmlCtor] ++ ((shadowInit cfg).map fun m => CtorEv.attachShadow (D.proto.lookup "attachShadow") m).toList ++
    D.fields.map (CtorEv.field ·.1)

/-- A static member of the class registered for the tag (`customElements.get(tag).x`,
    ce.class.extend: "static properties such as `formAssociated`"): D's statics, then C's
    (`observedAttributes`, step 2). -/
def staticLookup (D : Ext) (name : String) : Option (Option Nat) :=
  match D.statics.lookup name with
  | some i => some (some i)
  | none => if name = "observedAttributes" then some none else none

/-- ce.class.extend ("members added by the returned class are available on every element,
    including before the component instance exists"): a member that D defines and that no own
    property of the element shadows is found by every lookup, in every state of the host machine:
    before the first connection, with an instance, and after its destruction. -/
theorem extend_member (defs : List PropDef) (exports html : List String) (D : Ext) (name : String)
    (i : Nat) (hd : D.proto.lookup name = some i) (hf : D.fields.lookup name = none) :
    ∀ h : Host V, getAttr name h.own = none →
      lookup defs exports html D h name = some (.user i) := by
  intro h ho
  simp [lookup, ho, hf, hd]

theorem lookup_none {β : Type} (l : List (String × β)) (k : String) (h : ∀ p ∈ l, p.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.lookup]
    have : (k == p.1) = false := by simpa using fun e => h p (by simp) e.symm
    rw [this]
    exact ih (fun q hq => h q (by simp [hq]))

theorem lookup_prop (defs : List PropDef) (d : PropDef) (hd : d ∈ defs) :
    (defs.map fun e => (e.name, (Member.prop e.name : Member V))).lookup d.name =
      some (.prop d.name) := by
  induction defs with
  | nil => cases hd
  | cons e es ih =>
    simp only [List.map_cons, List.lookup]
    by_cases he : d.name = e.name
    · simp [he]
    · have : (d.name == e.name) = false := by simpa using he
      rw [this]
      rcases List.mem_cons.mp hd with x | x
      · exact absurd (x ▸ rfl) he
      · exact ih x

/-- ce.class.extend, ce.prop.get: on an element of D, reading a prop that D does not redefine (as a
    field or a prototype member) and that no own property shadows is HostPropGet of the host model,
    so every theorem on `getProp` holds for the elements of the class returned by `extend`. -/
theorem extend_prop_get (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (h : Host V) (d : PropDef) (hd : d ∈ C.defs)
    (hm : (["connectedCallback", "disconnectedCallback", "attributeChangedCallback",
      "addEventListener", "removeEventListener"] : List String).contains d.name = false)
    (hf : D.fields.lookup d.name = none) (hp : D.proto.lookup d.name = none)
    (ho : getAttr d.name h.own = none) :
    getX C O exports html D h d.name = some (getProp C O h d.name) := by
  have hc : (protoC (V := V) C.defs exports).lookup d.name = some (.prop d.name) := by
    unfold protoC
    rw [List.lookup_append, List.lookup_append]
    have h1 : ((["connectedCallback", "disconnectedCallback", "attributeChangedCallback",
        "addEventListener", "removeEventListener"] : List String).map
          fun n => (n, (Member.method n : Member V))).lookup d.name = none := by
      apply lookup_none
      intro p hp e
      simp only [List.mem_map] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      simp only at e
      rw [e] at hn
      have : (["connectedCallback", "disconnectedCallback", "attributeChangedCallback",
        "addEventListener", "removeEventListener"] : List String).contains d.name = true :=
        List.contains_iff_mem.mpr hn
      rw [this] at hm; cases hm
    rw [h1, lookup_prop C.defs d hd]; rfl
  simp [getX, lookup, ho, hf, hp, hc]

/-- ce.class.extend, ce.prop.set-before, ce.prop.set-sync: on an element of D, writing a prop that
    D does not redefine and that no own property shadows is HostPropSet of the host model. -/
theorem extend_prop_set (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (h : Host V) (d : PropDef) (v : V)
    (hc : (protoC (V := V) C.defs exports).lookup d.name = some (.prop d.name))
    (hf : D.fields.lookup d.name = none) (hp : D.proto.lookup d.name = none)
    (ho : getAttr d.name h.own = none) :
    setX C O exports html D h d.name v = some (setProp C O h d.name v) := by
  simp [setX, lookup, ho, hf, hp, hc]

/-- A member of D with the name of a prop replaces the accessor (the NOTE of
    sec-createcustomelementclass, for `title` or `hidden` the other way round): reading or writing
    it never reaches HostPropGet or HostPropSet, whatever the state of the host. -/
theorem extend_prop_shadowed (C : Comp V) (O : Oracle V) (exports html : List String) (D : Ext)
    (h : Host V) (name : String) (i : Nat) (v : V) (hp : D.proto.lookup name = some i)
    (hf : D.fields.lookup name = none) (ho : getAttr name h.own = none) :
    getX C O exports html D h name = none ∧ setX C O exports html D h name v = none := by
  simp [getX, setX, lookup, ho, hf, hp]

/-- sec-createcustomelementclass step 1.c and the NOTE after it, with ECMA-262 class
    construction: the constructor of an element of D calls `attachShadow` once when the
    configuration attaches a shadow root, with shadowInit; when D defines `attachShadow`, it is D's
    member that is called; and the call comes after the HTMLElement constructor and before any
    field of D is initialized (an override that reads a field of D finds none). -/
theorem extend_attach_shadow (D : Ext) (cfg : ShadowCfg) (m : ShadowMode)
    (hs : shadowInit cfg = some m) :
    construct D cfg = [.htmlCtor, .attachShadow (D.proto.lookup "attachShadow") m] ++
      D.fields.map (CtorEv.field ·.1) ∧
      ((construct D cfg).filter fun e => match e with | .attachShadow _ _ => true | _ => false).length
        = 1 := by
  refine ⟨by simp [construct, hs], ?_⟩
  simp only [construct, hs, Option.map_some, Option.toList_some, List.cons_append,
    List.nil_append, List.filter_cons]
  simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
  have : ((D.fields.map (CtorEv.field ·.1)).filter fun e => match e with
      | .attachShadow _ _ => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    simp
  rw [this]; rfl

/-- ce.class.shadow-none with ce.class.extend: without a shadow root nothing calls
    `attachShadow`, even when D defines it. -/
theorem extend_no_shadow (D : Ext) :
    construct D .none = [.htmlCtor] ++ D.fields.map (CtorEv.field ·.1) := by
  simp [construct, shadowInit]

/-- ce.class.extend ("static properties such as `formAssociated`"), ce.class.observed-attributes:
    a static member of D is a member of the registered class; `observedAttributes` is C's unless D
    defines it. -/
theorem extend_static (D : Ext) (name : String) (i : Nat) (hs : D.statics.lookup name = some i) :
    staticLookup D name = some (some i) ∧
      (D.statics.lookup "observedAttributes" = none →
        staticLookup D "observedAttributes" = some none) := by
  refine ⟨by simp [staticLookup, hs], fun h => by simp [staticLookup, h]⟩

end SvelteElements.CE.Ext
