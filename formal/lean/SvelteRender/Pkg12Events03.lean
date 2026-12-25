/-
  Annex D.6 (SvelteRender), work package 12-events-03: from the start tag of an element to its
  listeners (chapter 12, sec-attaching-event-attributes, sec-event-spread).

  `SvelteRender/Pkg12Events02.lean` attaches one event attribute, or applies one key of a merged object,
  to a node of a page (`POp.attr`, `POp.spread`), with EventAttributeTarget and IsDelegatedEventType.
  Here a page is made of elements: an element has a name, a namespace, property setters and a list of
  attributes and spread attributes (`Decl`), and its creation decides, attribute by attribute, what is an
  event attribute and what is set on the element.

  * `ES.element` creates an element: without spread attributes, the ordinary attributes are applied
    (`ordinary`, sec-applyattribute), then the event attributes are attached in source order
    (AttachEventAttribute, sec-attacheventattribute); with a spread attribute, and for `svelte:element`,
    ApplySpreadAttributes (sec-applyspreadattributes) runs with the steps of
    `SvelteRender/UnifySpread.lean`, and each event handler key that it applies is given to
    ApplySpreadEventHandler.
  * `EOp.update` applies the attributes again with the current values of the expressions: ApplySpreadAttributes
    for a merged object, and otherwise the attributes that are not event attributes (`Item.update`).
  * `Dom` is what is set on the element: its content attributes under the names that `setAttribute` and
    `removeAttribute` of the DOM give them, the properties that the runtime assigned, and the operations,
    each with the attribute or key that caused it.
  * `ES.run` dispatches an event with `Page.run`.

  JavaScript is not formalized: a function is a value of an arbitrary type `U`; an expression that is not
  a function expression is a number whose value `vals` gives.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events02Values
import SvelteRender.UnifySpread

namespace SvelteRender.Pkg12Events03

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02
open SvelteRender.Unify.Spread (SO EK Act evKey otherOnKey step4 stepKM step6)
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas)

variable {U : Type}

/-! ## Values -/

/-- The JavaScript values of attributes (sec-evaluateattributevalue): undefined, null, a Boolean, a
    String, or a function of user code. -/
inductive AV (U : Type) where
  | undef
  | null
  | bool (b : Bool)
  | str (s : String)
  | fn (u : U)
  deriving DecidableEq

/-- Whether a value is undefined or null. -/
def AV.nullish : AV U → Bool
  | .undef | .null => true
  | _ => false

/-- ToBoolean (ECMA-262). -/
def AV.truthy : AV U → Bool
  | .undef | .null => false
  | .bool b => b
  | .str s => s != ""
  | .fn _ => true

/-- The value as the value of a handler expression (sec-createhandlerfunction step 5). -/
def AV.toVal : AV U → Val U
  | .undef | .null => .nullish
  | .fn u => .fn u
  | _ => .other

/-- The facts of values that ApplySpreadAttributes reads (sec-applyspreadattributes). -/
def so [DecidableEq U] : SO (AV U) where
  sameValue a b := decide (a = b)
  nullish := AV.nullish
  isUndef v := match v with | .undef => true | _ => false
  isFn v := match v with | .fn _ => true | _ => false
  isStr v := match v with | .str _ => true | _ => false
  truthy := AV.truthy
  null := .null
  undef := .undef
  empty := .str ""
  false_ := .bool false
  classValue v := v

/-! ## Elements -/

/-- The aliases of attribute names (sec-attribute-value-evaluation). -/
def aliases : List (String × String) :=
  [("formnovalidate", "formNoValidate"), ("ismap", "isMap"), ("nomodule", "noModule"),
   ("playsinline", "playsInline"), ("readonly", "readOnly"), ("defaultvalue", "defaultValue"),
   ("defaultchecked", "defaultChecked"), ("srcobject", "srcObject"), ("novalidate", "noValidate"),
   ("allowfullscreen", "allowFullscreen"), ("disablepictureinpicture", "disablePictureInPicture"),
   ("disableremoteplayback", "disableRemotePlayback")]

/-- The property attribute names (sec-attribute-value-evaluation) that ApplyAttribute does not treat in
    an earlier step. -/
def propertyNames : List String :=
  ["async", "autoplay", "controls", "default", "defer", "disabled", "indeterminate", "inert", "loop",
   "multiple", "open", "required", "reversed", "seamless", "webkitdirectory", "volume"] ++
    aliases.map (·.2)

/-- An element: its name as written, whether it is an SVG or MathML element, and the names of its
    property setters (sec-setternames). -/
structure Kind where
  name : String
  foreign : Bool := false
  setters : List String := []

/-- A custom element: its name contains a hyphen (event.custom-element, sec-custom-elements). -/
def Kind.custom (K : Kind) : Bool := !K.foreign && K.name.toList.contains '-'

/-- ASCII lowercase ([Infra](https://infra.spec.whatwg.org/#ascii-lowercase)). -/
def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- The name of the content attribute that `setAttribute` and `removeAttribute` use: ASCII-lowercased on
    an HTML element ([DOM](https://dom.spec.whatwg.org/#dom-element-setattribute)). -/
def Kind.lc (K : Kind) (name : String) : String := if K.foreign then name else lower name

/-- The normalization of an attribute name (sec-attribute-value-evaluation,
    sec-applyspreadattributes step 6.i). -/
def Kind.norm (K : Kind) (name : String) : String :=
  if K.foreign || K.custom then name else (aliases.lookup (lower name)).getD (lower name)

/-- The facts of the element that ApplySpreadAttributes reads (sec-applyspreadattributes). -/
def Kind.ek (K : Kind) : EK where
  input := !K.foreign && K.name == "input"
  option := !K.foreign && K.name == "option"
  custom := K.custom
  hasSetter := K.setters.contains
  norm := K.norm

/-- An attribute as written in a start tag: `text` has no value (`true`), a text value, or a value with
    several chunks, evaluated; `expr` has an expression value (sec-event-attributes-syntax), a function
    expression or another expression; `spread` is a spread attribute whose object has these properties. -/
inductive Item (U : Type) where
  | text (name : String) (v : AV U)
  | expr (name : String) (e : HExpr U)
  | spread (props : List (String × HExpr U))

/-- IsEventAttribute (sec-iseventattribute): the name and the handler expression of an event attribute. -/
def Item.event : Item U → Option (String × HExpr U)
  | .expr name e => if startsWithOn name then some (name, e) else none
  | _ => none

/-- Whether an item is a spread attribute. -/
def Item.isSpread : Item U → Bool
  | .spread _ => true
  | _ => false

/-- An element of a template: the element, whether it is a `svelte:element`, and its attributes in source
    order. -/
structure Decl (U : Type) where
  kind : Kind
  dynamic : Bool := false
  items : List (Item U)

/-- Whether the attributes are applied together as one merged object (sec-event-spread): the element has a
    spread attribute, or is a `svelte:element`. -/
def Decl.merges (d : Decl U) : Bool := d.dynamic || d.items.any Item.isSpread

/-- The event attributes of the element, in source order. -/
def Decl.events (d : Decl U) : List (String × HExpr U) := d.items.filterMap Item.event

/-- The value of an expression. -/
def evalE (vals : Nat → AV U) : HExpr U → AV U
  | .func u => .fn u
  | .expr n => vals n

/-- The attributes and spread properties with their values, in source order
    (sec-applyspreadattributes step 2). -/
def evalItems (vals : Nat → AV U) (items : List (Item U)) : List (String × AV U) :=
  items.flatMap fun
    | .text n v => [(n, v)]
    | .expr n e => [(n, evalE vals e)]
    | .spread ps => ps.map fun p => (p.1, evalE vals p.2)

/-! ## What is set on an element -/

/-- An operation on an element, with the attribute or the key of the merged object that caused it. -/
abbrev DOp (U : Type) := Unify.Spread.Op (AV U)

/-- What is set on an element: its content attributes by their names in the DOM, the properties that the
    runtime assigned, and the operations performed. -/
structure Dom (U : Type) where
  attrs : String → Option (AV U) := fun _ => none
  props : String → Option (AV U) := fun _ => none
  trace : List (DOp U) := []

/-- Performs one operation. `class`, `style`, event handlers and `autofocus` are recorded only. -/
def Dom.perform (K : Kind) (d : Dom U) (o : DOp U) : Dom U :=
  let d := { d with trace := d.trace ++ [o] }
  match o.act with
  | .setAttr n v => { d with attrs := fun m => if m = K.lc n then some v else d.attrs m }
  | .removeAttr n => { d with attrs := fun m => if m = K.lc n then none else d.attrs m }
  | .setProp n v => { d with props := fun m => if m = n then some v else d.props m }
  | _ => d

/-- Performs the operations `as` for the attribute or key `k`. -/
def Dom.performAll (K : Kind) (d : Dom U) (k : String) (as : List (Act (AV U))) : Dom U :=
  (as.map fun a => (⟨k, a⟩ : DOp U)).foldl (Dom.perform K) d

/-- The operations for an attribute of an element without spread attributes that is not an event attribute
    (sec-attribute-runtime-client, sec-applyattribute, sec-setcustomelementdata); `static` tells that it
    has no value or a text value. The `value` of a `select` and of a `textarea` is outside the model. -/
def ordinary (K : Kind) (name : String) (static : Bool) (v : AV U) : List (Act (AV U)) :=
  let n := K.norm name
  if K.lc name == "class" || K.lc name == "style" then [.classStyle v]
  else if K.custom then
    if K.setters.contains name then [.setProp name v]
    else if v.nullish then [.removeAttr name] else [.setAttr name v]
  else if static && !["autofocus", "muted", "defaultValue", "defaultChecked"].contains name then
    [.setAttr name (match v with | .bool _ => .str "" | v => v)]
  else if n == "autofocus" then (if v.truthy then [.autofocus v] else [])
  else if n == "value" then [.setProp n (if v.nullish then .str "" else v)]
  else if n == "selected" then (if v.truthy then [.setAttr n (.str "")] else [.removeAttr n])
  else if n == "muted" || n == "checked" || propertyNames.contains n then [.setProp n v]
  else if v.nullish then [.removeAttr n]
  else if (match v with | .str _ => false | _ => true) && K.setters.contains n then [.setProp n v]
  else [.setAttr n v]

/-- An item of an element without spread attributes, when the ordinary attributes are applied
    (sec-attribute-runtime-client): an event attribute sets nothing (sec-applyattribute step 2). -/
def Item.apply (K : Kind) (vals : Nat → AV U) (d : Dom U) (i : Item U) : Dom U :=
  match i.event with
  | some _ => d
  | none => match i with
    | .text n v => d.performAll K n (ordinary K n true v)
    | .expr n e => d.performAll K n (ordinary K n false (evalE vals e))
    | .spread _ => d

/-- An item of an element without spread attributes, when the render effect of its attributes runs again
    (sec-attribute-runtime-client): an attribute whose value is an expression that is not a function
    expression is applied with the current value; an event attribute sets nothing. -/
def Item.update (K : Kind) (vals : Nat → AV U) (d : Dom U) (i : Item U) : Dom U :=
  match i with
  | .expr _ (.expr _) => i.apply K vals d
  | _ => d

section

variable [DecidableEq U]

/-- The element as the steps of ApplySpreadAttributes read it: `has_attribute` finds a content attribute
    by its name in the DOM (sec-applyspreadattributes step 6.c). -/
def Dom.view (K : Kind) (d : Dom U) : Unify.Spread.ElS (AV U) := ⟨fun k => d.attrs (K.lc k), d.props, []⟩

/-- Step 6 of ApplySpreadAttributes for one entry of the merged object (sec-applyspreadattributes,
    `Unify.Spread.step6`). -/
def Dom.key (K : Kind) (prev : Obj (AV U)) (d : Dom U) (p : String × AV U) : Dom U :=
  d.performAll K p.1 (step6 so K.ek (d.view K) prev p.1 p.2)

/-- Step 5 of ApplySpreadAttributes (sec-applyspreadattributes, attr.spread.input-type-first), and whether
    step 6 skips the key `type`. -/
def Dom.typeFirst (K : Kind) (prev next : Obj (AV U)) (d : Dom U) : Dom U × Bool :=
  if K.ek.input && ohas next "type" && ohas next "value" then
    let tv := (oget next "type").getD .undef
    let pv := (oget prev "type").getD .undef
    if tv ≠ pv ∨ (tv = .undef ∧ (d.attrs (K.lc "type")).isSome) then
      (d.performAll K "type" (stepKM so K.ek (d.view K) "type" tv pv), true)
    else (d, true)
  else (d, false)

/-- The merged object of ApplySpreadAttributes (sec-applyspreadattributes steps 1 to 4). -/
def nextObj (prev : Obj (AV U)) (items : List (String × AV U)) : Obj (AV U) :=
  step4 so (withRemoved .null prev (merge items))

/-- ApplySpreadAttributes (sec-applyspreadattributes): what is set on the element, and the merged
    object. -/
def Dom.applySpread (K : Kind) (d : Dom U) (prev : Obj (AV U)) (items : List (String × AV U)) :
    Dom U × Obj (AV U) :=
  let next := nextObj prev items
  let (d1, skip) := d.typeFirst K prev next
  ((next.filter fun p => !(skip && p.1 == "type")).foldl (Dom.key K prev) d1, next)

end

/-- The event handler of an operation: the key and its value (sec-applyspreadattributes step 6.e). -/
def eventOf (o : DOp U) : Option (String × AV U) := match o.act with
  | .event v => some (o.key, v)
  | _ => none

/-! ## Pages of elements -/

/-- An element of the page: its template, what is set on it, and its merged object (empty without spread
    attributes). -/
structure El (U : Type) where
  decl : Decl U
  dom : Dom U
  prev : Obj (AV U)

/-- A page of elements: the page of `Pkg12Events02`, the values of the expressions, the elements that
    components created, by node. -/
structure ES (U : Type) where
  page : Page U
  vals : Nat → AV U
  els : Nat → Option (El U)

/-- The page before any operation. -/
def ES.init : ES U := ⟨Page.init, fun _ => .undef, fun _ => none⟩

/-- An operation: `other` is an operation on the tree, on the roots, of user code, or an event attribute of
    `svelte:window`, `svelte:document` or `svelte:body` (`POp`); `element` creates an element; `set` gives
    an expression a new value; `update` runs the render effect of the attributes of an element. -/
inductive EOp (U : Type) where
  | other (o : POp U)
  | element (d : Decl U)
  | set (n : Nat) (v : AV U)
  | update (x : Nat)

/-- The event attributes and spread event handlers of elements are attached by `element` and `update`
    only. -/
def isOther : POp U → Bool
  | .attr .. | .spread .. => false
  | _ => true

/-- Attaches the event attributes `evs` to the node `x`, in source order (sec-attacheventattribute). -/
def attachAll (x : Nat) (D : Page U) (evs : List (String × HExpr U)) : Page U :=
  evs.foldl (fun D p => pstep D (.attr x p.1 p.2)) D

/-- Applies the event handler keys `evs` to the node `x`, in order (sec-applyspreadeventhandler). -/
def spreadAll (x : Nat) (D : Page U) (evs : List (String × AV U)) : Page U :=
  evs.foldl (fun D p => pstep D (.spread x p.1 p.2.toVal)) D

/-- Records an element. -/
def ES.put (S : ES U) (x : Nat) (e : El U) : Nat → Option (El U) :=
  fun y => if y = x then some e else S.els y

section

variable [DecidableEq U]

/-- ApplySpreadAttributes on the node `x` of the page `D` (sec-applyspreadattributes,
    sec-applyspreadeventhandler), for the element `el`. -/
def ES.spread (S : ES U) (D : Page U) (x : Nat) (el : El U) : ES U :=
  let r := Dom.applySpread el.decl.kind { el.dom with trace := [] } el.prev (evalItems S.vals el.decl.items)
  { page := spreadAll x D (r.1.trace.filterMap eventOf)
    vals := S.vals
    els := S.put x ⟨el.decl, { r.1 with trace := el.dom.trace ++ r.1.trace }, r.2⟩ }

/-- Creates an element (sec-attaching-event-attributes, sec-attribute-runtime-client, sec-event-spread). It
    is a new node, without a parent. Two attributes with the same name are a compile error
    (sec-attributes-early-errors): then nothing happens. -/
def ES.element (S : ES U) (d : Decl U) : ES U :=
  let x := S.page.doc.size
  let D := pstep S.page .create
  if d.merges then S.spread D x ⟨d, {}, []⟩
  else if (d.events.map (·.1)).Nodup then
    { page := attachAll x D d.events
      vals := S.vals
      els := S.put x ⟨d, d.items.foldl (Item.apply d.kind S.vals) {}, []⟩ }
  else S

/-- One operation (see `EOp`). -/
def estep (S : ES U) : EOp U → ES U
  | .other o => if isOther o then { S with page := pstep S.page o } else S
  | .element d => S.element d
  | .set n v => { S with vals := fun m => if m = n then v else S.vals m }
  | .update x => match S.els x with
    | some el => if el.decl.merges then S.spread S.page x el
      else { S with els := S.put x { el with dom := el.decl.items.foldl (Item.update el.decl.kind S.vals) el.dom } }
    | none => S

/-- The pages of elements that operations produce. -/
def EReach (S : ES U) : Prop := ∃ os : List (EOp U), S = os.foldl estep ES.init

end

/-- What the functions of user code do in a dispatch: their effects on it, and which call
    `preventDefault()`. -/
structure Effects (U : Type) where
  fx : U → Eff
  prevents : U → Bool

/-- The functions and values of a dispatch on the page. -/
def ES.fns (S : ES U) (A : Effects U) : Fns U := ⟨fun n => (S.vals n).toVal, A.fx, A.prevents⟩

/-- The dispatch of an event of type `ty` on the node `t` (`Page.run`). -/
def ES.run (S : ES U) (A : Effects U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) : XSt U :=
  S.page.run (S.fns A) top ty composed bubbles cancelable t {}

end SvelteRender.Pkg12Events03
