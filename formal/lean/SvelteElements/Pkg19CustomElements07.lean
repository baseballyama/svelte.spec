/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": the attributes of custom elements in
  templates over whole programs (sec-custom-element-data).

  `Full/Data.lean` gives the action of one call of SetCustomElementData (`setCEData`) for a given set of
  setters. Here the call is performed by the `render` effects of a page:

  * `Prog`: code of the program, the expression of an attribute or a setter: it reads signals, asks
    `$effect.tracking()`, writes to the console and returns. Get records a dependency exactly when a
    reaction is active (`runP`, sec-get);
  * `El`: an element of a template with its own properties, its prototype chain up to
    `Element.prototype`, its content attributes and the Strings that SetCustomElementData last set.
    `setterNames` is SetterNames (sec-setternames), `assign` the assignment of a property (ECMA-262
    OrdinarySet: the nearest property of that name decides);
  * `St`: the page: the values of the signals, the custom element registry, the elements, the effects, the
    active reaction, the events of the page (`SvelteRender/Pkg12Events03.lean`: the listeners and
    delegated handlers of event attributes), and the trace of what happened;
  * `Op`, `step`: a program mounts elements, defines custom element classes (which upgrades the elements
    that exist), changes signals, flushes, and performs the operations of the page on nodes and handlers.

  `Reach` is the set of the states that programs reach. The theorems are in
  `Pkg19CustomElements07Reqs.lean`, on the invariants of `Pkg19CustomElements07Inv.lean`; spread
  attributes are in `Pkg19CustomElements07Spread.lean`.
-/
import SvelteElements.Full.Data
import SvelteElements.HostProofs
import SvelteRender.Pkg12Events03Reqs
import SvelteReactivity.Basic

namespace SvelteElements.Pkg19CustomElements07

open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events02 (HExpr startsWithOn POp)
open SvelteRender.Pkg12Events03 (ES EOp estep EReach AV)

/-! ## Code of the program -/

/-- Code of the program: the expression of an attribute, or the body of a setter. `get` is Get
    (sec-get), `tracking` is `$effect.tracking()` (sec-effect-tracking), `out` a call of
    `console.log`. -/
inductive Prog (V : Type) where
  | ret (v : V)
  | get (s : Sig) (k : V → Prog V)
  | tracking (k : Bool → Prog V)
  | out (w : V) (k : Prog V)

/-- What the code belongs to: the setter called for an attribute of an element, or (none) the expression of
    an attribute. -/
abbrev Site := Option (Nat × String)

/-! ## Elements -/

/-- A property of an object: a data property, or an accessor property with its setter, if it has one. -/
inductive Slot (V : Type) where
  | data (v : V)
  | acc (set : Option (V → Prog V))

/-- The properties of one object. -/
abbrev Layer (V : Type) := List (String × Slot V)

/-- A definition in the custom element registry (`customElements.define`): the name, the local name of
    the elements it applies to (the option `extends`, or the name itself), the properties that the constructor
    defines on the instance, and the prototypes of the class before those of the element it extends. -/
structure Def (V : Type) where
  name : String
  ext : String
  own : Layer V := []
  layers : List (Layer V)

/-- An attribute of a start tag: a text value (none without a value), or an expression, as code that is
    evaluated and as the handler expression that it is when the attribute is an event attribute
    (sec-event-attributes-syntax). -/
inductive Item (V U : Type) where
  | text (name : String) (s : Option String)
  | expr (name : String) (code : Prog V) (h : HExpr U)

/-- An element of a template without spread attributes: its name, the value of its `is` attribute (a text
    value), and its other attributes in source order. -/
structure TEl (V U : Type) where
  name : String
  is : Option String := none
  items : List (Item V U)

variable {V U : Type}

/-- The name of an attribute as written. -/
def Item.name : Item V U → String
  | .text n _ => n
  | .expr n _ _ => n

/-- The event attributes of an element, in source order (sec-iseventattribute, ce.data.event-attribute):
    those whose name starts with `on` and whose value is an expression. -/
def Item.event : Item V U → Option (String × HExpr U)
  | .expr n _ h => if startsWithOn n then some (n, h) else none
  | .text .. => none

/-- The attributes that have their own clauses (sec-custom-element-data-client): `class`, `style` and
    `autofocus`. -/
def special (n : String) : Bool := ["class", "style", "autofocus"].contains (lower n)

/-- A custom element of a template (sec-custom-element-data, ce.data.is-attribute): its name contains `-`, or
    it has an `is` attribute. -/
def TEl.custom (t : TEl V U) : Bool := t.name.toList.contains '-' || t.is.isSome

/-- The key of a custom element (sec-setcustomelementdata step 2). -/
def TEl.key (t : TEl V U) : String := ceKey t.name t.is

/-- What the model takes from the platform: the operations of JavaScript values (`DOracle`), the value
    true and the value of a String with their ECMA-262 facts (typeof and ToString), the prototype chain of an element with a local name before
    `Element.prototype`, and the properties of the objects from `Element.prototype` on. -/
structure World (V : Type) where
  D : DOracle V
  yes : V
  str : String → V
  proto : String → List (Layer V)
  above : Layer V
  yes_kind : D.kind yes = .prim
  yes_str : D.toStr yes = "true"
  str_kind : ∀ s, D.kind (str s) = .prim
  str_str : ∀ s, D.toStr (str s) = s

/-- The attributes that are applied with SetCustomElementData (sec-custom-element-data-client), with the
    code of their values: all but the event attributes, `class`, `style` and `autofocus`; an attribute
    without a value has the value true. The names are those written in the source (ce.data.case). -/
def Item.data (W : World V) (i : Item V U) : Option (String × Prog V) :=
  if i.event.isSome || special i.name then none
  else match i with
    | .text n none => some (n, .ret W.yes)
    | .text n (some s) => some (n, .ret (W.str s))
    | .expr n c _ => some (n, c)

/-- The attributes of an element that are applied with SetCustomElementData. -/
def TEl.data (W : World V) (t : TEl V U) : List (String × Prog V) := t.items.filterMap (Item.data W)

/-- An element that a template created: its start tag, its own properties, its prototype chain before
    `Element.prototype`, whether a class of the registry was applied to it, its content attributes (by
    their names in the DOM, lowercased), and the Strings that SetCustomElementData last set, by attribute
    name (sec-setcustomelementdata step 7). -/
structure El (V U : Type) where
  src : TEl V U
  own : Layer V := []
  layers : List (Layer V)
  up : Bool := false
  attrs : List (String × String)
  last : List (String × String) := []

/-- The property that an assignment finds: the nearest one of that name on the element and its prototype
    chain (ECMA-262 OrdinarySet). -/
def El.slot (W : World V) (el : El V U) (n : String) : Option (Slot V) :=
  (el.own :: el.layers ++ [W.above]).findSome? (getAttr n)

/-- The names of the accessor properties with a setter of an object. -/
def setterKeys (l : Layer V) : List String :=
  l.filterMap fun p => match p.2 with | .acc (some _) => some p.1 | _ => none

/-- SetterNames(el) (sec-setternames): the names of the properties with a setter on the element and on
    its prototype chain before `Element.prototype`, without `innerHTML`, `textContent` and
    `innerText`. -/
def El.setterNames (el : El V U) : List String :=
  ((el.own :: el.layers).flatMap setterKeys).filter
    fun n => !["innerHTML", "textContent", "innerText"].contains n

/-- Whether a definition applies to an element (HTML, "look up a custom element definition"): its local name
    is that of the element, and its name is the local name or the value of `is`. -/
def Def.applies (d : Def V) (t : TEl V U) : Bool :=
  d.ext == t.name && (d.name == t.name || t.is == some d.name)

/-- The upgrade of an element (HTML, "upgrade an element"): the constructor defines its properties, and the
    element gets the prototype chain of the class. The properties that it had stay. -/
def El.upgrade (W : World V) (d : Def V) (el : El V U) : El V U :=
  if !el.up && d.applies el.src then
    { el with own := d.own.foldl (fun o p => setAttr p.1 p.2 o) el.own
              layers := d.layers ++ W.proto el.src.name, up := true }
  else el

/-- A new element (sec-instantiateregularelement): with the class of the registry, if it has one. -/
def El.new (W : World V) (reg : List (Def V)) (t : TEl V U) : El V U :=
  let el : El V U :=
    { src := t, layers := W.proto t.name, attrs := (t.is.map fun k => ("is", k)).toList }
  match reg.find? (·.applies t) with
  | some d => el.upgrade W d
  | none => el

/-! ## The page -/

/-- What happens on a page: a call of SetCustomElementData for the attribute `n` of the element `x`, with
    the value, whether the key was registered at that time and whether SetterNames of the element contained
    `n`; the assignment of a property; a setter called with a value; an assignment that finds an accessor
    without a setter; `setAttribute(n, s)` (some) or the removal of the attribute `n`; an answer of
    `$effect.tracking()`; an output of the code; an attribute with a clause of its own (`class`, `style`,
    `autofocus`); an attribute of an element that is not a custom element (sec-applyattribute). -/
inductive Event (V : Type) where
  | call (x : Nat) (n : String) (v : V) (reg hs : Bool)
  | assign (x : Nat) (n : String) (v : V)
  | recv (x : Nat) (n : String) (v : V)
  | refused (x : Nat) (n : String)
  | attr (x : Nat) (n : String) (s : Option String)
  | track (w : Site) (b : Bool)
  | out (w : Site) (v : V)
  | other (x : Nat) (n : String)
  | plain (x : Nat) (n : String)

/-- The `render` effect of an attribute (sec-custom-element-data-client): its element, its name, its
    expression, the value that it applied last, [[Deps]] of its last run, and whether it is scheduled. An
    attribute whose expression reads no state is the case of an effect without dependencies. -/
structure Eff (V : Type) where
  el : Nat
  name : String
  code : Prog V
  prev : Option V := none
  deps : List Sig := []
  dirty : Bool := true

/-- The page. `σ` gives the values of the signals; `seen` the keys that SetCustomElementData found defined
    (sec-setcustomelementdata step 3); `active` is ActiveReaction with the dependencies that it has recorded
    so far; `ev` the page of `SvelteRender/Pkg12Events03.lean`, whose nodes are the elements. -/
structure St (V U : Type) where
  σ : Sig → V
  reg : List (Def V) := []
  seen : List String := []
  els : Nat → Option (El V U) := fun _ => none
  effs : List (Eff V) := []
  active : Option (List Sig) := none
  ev : ES U := ES.init
  trace : List (Event V) := []

/-- Whether `customElements.get(k)` is not undefined. -/
def registered (reg : List (Def V)) (k : String) : Bool := reg.any (·.name == k)

/-- AddDependency (sec-adddependency): a signal is recorded once. -/
def addDep (s : Sig) (l : List Sig) : List Sig := if l.contains s then l else l ++ [s]

/-- Runs code of the site `w`. Get records the signal with the active reaction, if there is one (sec-get
    step 4), and `$effect.tracking()` is whether there is one (sec-effect-tracking). -/
def runP (w : Site) : Prog V → St V U → V × St V U
  | .ret v, S => (v, S)
  | .get s k, S => runP w (k (S.σ s)) { S with active := S.active.map (addDep s) }
  | .tracking k, S =>
    runP w (k S.active.isSome) { S with trace := S.trace ++ [.track w S.active.isSome] }
  | .out u k, S => runP w k { S with trace := S.trace ++ [.out w u] }

/-- Changes an element. -/
def St.put (S : St V U) (x : Nat) (el : El V U) : St V U :=
  { S with els := fun y => if y = x then some el else S.els y }

/-- Appends events to the trace. -/
def St.log (S : St V U) (es : List (Event V)) : St V U := { S with trace := S.trace ++ es }

/-- The assignment of the property `n` of the element `x` (sec-setcustomelementdata step 5, ECMA-262
    OrdinarySet): the setter of the nearest property is called, or the value becomes an own data
    property. -/
def assign (W : World V) (S : St V U) (x : Nat) (el : El V U) (n : String) (v : V) : St V U :=
  let S := S.log [.assign x n v]
  match el.slot W n with
  | some (.acc (some f)) => (runP (some (x, n)) (f v) (S.log [.recv x n v])).2
  | some (.acc none) => S.log [.refused x n]
  | _ => S.put x { el with own := setAttr n (.data v) el.own }

/-- Performs the action of SetCustomElementData (sec-setcustomelementdata steps 5 to 7). The DOM
    lowercases the names of `setAttribute` and `removeAttribute`. -/
def perform (W : World V) (S : St V U) (x : Nat) (el : El V U) (n : String) : DataAct V → St V U
  | .prop v => assign W S x el n v
  | .removeAttr =>
    (S.put x { el with attrs := remAttr (lower n) el.attrs }).log
      (if (getAttr (lower n) el.attrs).isSome then [.attr x n none] else [])
  | .setAttr s => (S.put x { el with attrs := setAttr (lower n) s el.attrs }).log [.attr x n (some s)]
  | .nothing => S

/-- SetCustomElementData(el, name, value) (sec-setcustomelementdata) on the element `x` of a page: step 1
    clears the active reaction for the rest of the steps (ce.data.untracked), steps 2 and 3 use the key and
    the registry, and `setCEData` (`Full/Data.lean`) decides the action. -/
def setData (W : World V) (S : St V U) (x : Nat) (n : String) (v : V) : St V U :=
  match S.els x with
  | none => S
  | some el =>
    let reg := registered S.reg el.src.key
    let r := setCEData W.D el.src.key reg el.setterNames ⟨S.seen, el.last⟩ n v
    let el := { el with last := r.2.last }
    let S1 := ({ S with active := none, seen := r.2.seen }.log
      [.call x n v reg (el.setterNames.contains n)]).put x el
    { perform W S1 x el n r.1 with active := S.active }

section
variable [DecidableEq V] [DecidableEq U]

/-- A run of the effect of an attribute (sec-updatereaction, sec-custom-element-data-client): the
    expression is evaluated with the effect as the active reaction, and SetCustomElementData is performed,
    inside the effect, when the value is not the one applied last (ce.data.update). Equality of values
    stands for SameValue. -/
def runE (W : World V) (S : St V U) (e : Eff V) : St V U × Eff V :=
  let r := runP none e.code { S with active := some [] }
  let S1 := if e.prev = some r.1 then r.2 else setData W r.2 e.el e.name r.1
  ({ S1 with active := S.active },
    { e with prev := some r.1, deps := S1.active.getD [], dirty := false })

/-- Runs the effects that are scheduled, in the order of their creation (sec-flush). -/
def runAll (W : World V) : St V U → List (Eff V) → St V U × List (Eff V)
  | S, [] => (S, [])
  | S, e :: es =>
    let r := if e.dirty then runE W S e else (S, e)
    let q := runAll W r.1 es
    (q.1, r.2 :: q.2)

/-- The element as `SvelteRender/Pkg12Events03.lean` sees it: its event attributes. The other attributes
    belong to this model. -/
def TEl.decl (t : TEl V U) : SvelteRender.Pkg12Events03.Decl U :=
  { kind := { name := t.name }, items := (t.items.filterMap Item.event).map fun p => .expr p.1 p.2 }

/-- The start tags that the model covers: distinct attribute names (a compile error otherwise,
    sec-attributes-early-errors), and `is` only as `TEl.is`. -/
def TEl.ok (t : TEl V U) : Bool :=
  decide ((t.items.map Item.name).Nodup) && t.items.all fun i => lower i.name != "is"

/-- The effects of the attributes of a new element. -/
def TEl.effs (W : World V) (t : TEl V U) (x : Nat) : List (Eff V) :=
  (t.data W).map fun p => { el := x, name := p.1, code := p.2 }

/-- Creates an element (sec-instantiateregularelement): its event attributes are attached, and on a
    custom element the effects of its other attributes run, in source order. -/
def mount (W : World V) (S : St V U) (t : TEl V U) : St V U :=
  if t.ok then
    let x := S.ev.page.doc.size
    let S1 := ({ S with ev := estep S.ev (.element t.decl) }).put x (El.new W S.reg t)
    let S2 := S1.log ((t.items.filter fun i => i.event.isNone && special i.name).map fun i => .other x i.name)
    if t.custom then
      let r := runAll W S2 (t.effs W x)
      { r.1 with effs := S.effs ++ r.2 }
    else S2.log ((t.data W).map fun p => .plain x p.1)
  else S

/-- An operation of a program: it creates an element, defines a class (`customElements.define`), gives the
    signals new values (an assignment to state, with the values that the deriveds then have), flushes
    (sec-flush), inserts, removes or registers nodes, or gives a handler expression a new value. -/
inductive Op (V U : Type) where
  | mount (t : TEl V U)
  | define (d : Def V)
  | set (σ : Sig → V)
  | flush
  | node (o : POp U)
  | handler (n : Nat) (v : AV U)

/-- One operation. A write schedules the effects with a dependency whose value changed
    (sec-markreactions). The elements that exist when a class is defined are connected, so they are
    upgraded. A name is defined once. -/
def step (W : World V) (S : St V U) : Op V U → St V U
  | .mount t => mount W S t
  | .define d =>
    if registered S.reg d.name then S
    else { S with reg := S.reg ++ [d], els := fun x => (S.els x).map (El.upgrade W d) }
  | .set σ => { S with σ, effs := S.effs.map fun e =>
      { e with dirty := e.dirty || e.deps.any fun s => decide (σ s ≠ S.σ s) } }
  | .flush => let r := runAll W S S.effs; { r.1 with effs := r.2 }
  | .node o => { S with ev := estep S.ev (.other o) }
  | .handler n v => { S with ev := estep S.ev (.set n v) }

/-- The states that programs reach, from any values of the signals. -/
def Reach (W : World V) (S : St V U) : Prop :=
  ∃ (σ : Sig → V) (ops : List (Op V U)), S = ops.foldl (step W) { σ }

end

/-! ## What the trace says -/

/-- A call of SetCustomElementData for an attribute: the value, whether the key was registered, and whether
    the element had a setter of that name. -/
structure Call (V : Type) where
  val : V
  reg : Bool
  hs : Bool
deriving DecidableEq

/-- The calls of SetCustomElementData for the attribute `n` of the element `x`, in order. -/
def calls (x : Nat) (n : String) (T : List (Event V)) : List (Call V) :=
  T.filterMap fun
    | .call y m v r h => if y = x ∧ m = n then some ⟨v, r, h⟩ else none
    | _ => none

/-- The values assigned to the property `n` of the element `x`, in order. -/
def assigned (x : Nat) (n : String) (T : List (Event V)) : List V :=
  T.filterMap fun
    | .assign y m v => if y = x ∧ m = n then some v else none
    | _ => none

/-- Whether the requirements ask that a call assigns the property: a registered element with the setter
    (ce.data.setter), or an object value on an element that is not defined (ce.data.undefined-object). -/
def Call.toProp (D : DOracle V) (c : Call V) : Bool :=
  (c.reg && c.hs) || (!c.reg && decide (D.kind c.val = .object))

/-- The attribute that a value gives: none for undefined and null, otherwise its String. -/
def attrOf (D : DOracle V) (v : V) : Option String :=
  if D.kind v = .undef ∨ D.kind v = .null then none else some (D.toStr v)

/-- The attribute that the requirements ask for after a list of calls: that of the last one that does not
    assign the property. -/
def attrAfter (D : DOracle V) (cs : List (Call V)) : Option String :=
  cs.foldl (fun a c => if c.toProp D then a else attrOf D c.val) none

end SvelteElements.Pkg19CustomElements07
