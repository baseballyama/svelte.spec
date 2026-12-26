/-
  Annex D.6 (SvelteRender), work package 02-markup-09: the attributes of a regular element on the client,
  with DOM properties (sec-attribute-runtime, sec-applyattribute).

  `SvelteRender/Attrs.lean` computes the content attributes of an element from the current values, and does
  not know properties. Here an element of the DOM (`Dom`) has content attributes, which may be in the XLink
  namespace, the value and the checkedness of a form control with their dirty flags, its child text, and the
  properties that no attribute reflects. What a property assignment does is given by an interface
  description (`Idl`, `PKind`): it reflects an attribute, or it has a state of its own. `Idl` is a parameter:
  the theorems hold for every one; `htmlIdl` (`Pkg02Markup09Html.lean`) is the one of the executable.

  * `route` is the case split of sec-attribute-runtime-client and of steps 1 to 14 of ApplyAttribute
    (sec-applyattribute), for an attribute with its name as written;
  * `apply` is what the step does with the evaluated value;
  * `template` are the static attributes, `create` applies the other ones in source order, `update` evaluates
    them again and applies those whose value is not SameValue to the previous one (attr.runtime.update);
  * `Reach` are the states of an element after its creation, updates and changes by the user;
  * `settle` runs the microtasks of `autofocus` for the elements of a page.

  Outside this model (Annex D.6): `class` and `style`, event listeners, and the selection of a `select`
  (`Route.other`, `Route.event`, `Route.select`), which other modules describe; custom elements
  (`Route.custom`, `SvelteElements`); a `type` attribute of an `input` that is not text.
  The theorems are in `Pkg02Markup09Frame.lean`, `Pkg02Markup09Route.lean`, `Pkg02Markup09Thm.lean` and
  `Pkg02Markup09Form.lean`.
-/
import SvelteRender.Lower
import SvelteRender.Attrs
import SvelteRender.Oracle

namespace SvelteRender.Pkg02Markup09

open SvelteCore

variable {V : Type}

/-! ## Values -/

/-- The operations on JavaScript values that attributes need besides `RCtx`: ToString, also of undefined and
    null (`setAttribute` and the String properties of the DOM convert with it); the String that a numeric
    property such as `value` of `progress` writes for a value; SameValue. -/
structure ACtx (V : Type) extends RCtx V where
  toStr : V → R V String
  toDouble : V → R V String
  sameValue : V → V → Bool

/-- The facts of ECMA-262 about these operations that the theorems use. -/
structure Laws (C : ACtx V) : Prop where
  /-- SameValue holds only for the same value. -/
  same_eq : ∀ a b, C.sameValue a b = true → a = b
  /-- StringifyTextValue is ToString, except for undefined and null (sec-stringifytextvalue). -/
  text_nullish : ∀ v, C.nullish v = true → C.text v = .ok ""
  text_str : ∀ v, C.nullish v = false → C.text v = C.toStr v
  /-- ToString of a String is the String. -/
  str_string : ∀ v s, C.string? v = some s → C.toStr v = .ok s
  string_ofString : ∀ s, C.string? (C.ofString s) = some s
  nullish_ofString : ∀ s, C.nullish (C.ofString s) = false
  /-- ToBoolean of `true` and of Strings. -/
  truthy_true : C.truthy C.true_ = true
  truthy_ofString : ∀ s, C.truthy (C.ofString s) = (s != "")

/-- The operations taken from a runtime oracle (sec-annex-d-render-javascript); `num` is the conversion of a
    value for a numeric property. -/
def ACtx.ofOracle {H : Type} (O : JsOracle V H) (E : Env V H) (num : V → R V String) : ACtx V :=
  { ctxOf O E with
    toStr := fun v => runO E (O.toStr (host []) v)
    toDouble := num
    sameValue := O.sameValue }

/-! ## The DOM -/

/-- What the assignment of a property of an element does (the DOM and HTML standards):

* `none`: the element has no such property; the assignment makes an ordinary JavaScript property;
* `own`: a property with a state that no content attribute reflects (`muted`, `indeterminate`, `volume`,
  `srcObject`, event handler properties);
* `bool a`, `str a`, `num a`: it reflects the content attribute `a` as a boolean, String or number;
* `flag a y n`: it sets the attribute `a` to `y` for a truthy and to `n` for a falsy value (`translate`,
  `draggable`, `spellcheck`);
* `value`, `checked`, `defaultValue`, `defaultChecked`: the properties of a form control. -/
inductive PKind where
  | none
  | own
  | bool (a : String)
  | str (a : String)
  | num (a : String)
  | flag (a yes no : String)
  | value
  | checked
  | defaultValue
  | defaultChecked
deriving Repr, DecidableEq

/-- The interface of the elements: the kind of each property for a namespace and a local name; the names that
    the HTML parser puts in the XLink namespace on SVG and MathML elements; the `type` values with which the
    value of an `input` is a state of its own (with the others, `value` reflects the content attribute); and
    the value sanitization algorithm of each `type`. -/
structure Idl where
  kind : Ns → String → String → PKind
  foreign : String → Bool
  ownValue : String → Bool
  sanitize : String → String → String

/-- Value sanitization is idempotent (HTML, the value sanitization algorithm). -/
def Idl.SanIdem (I : Idl) : Prop := ∀ t s, I.sanitize t (I.sanitize t s) = I.sanitize t s

/-- A content attribute: whether it is in the XLink namespace, and its qualified name. -/
abbrev Key := Bool × String

/-- An element: its content attributes; the values assigned to properties with a state of their own; the value
    of a form control if its dirty value flag is set, and otherwise none (then the value is the default value);
    the same for the checkedness; its child text (the default value of a `textarea`); and the number of
    microtasks of step 4 of ApplyAttribute that it has queued. -/
structure Dom (V : Type) where
  attrs : List (Key × String) := []
  props : List (String × V) := []
  value : Option String := .none
  checked : Option Bool := .none
  text : String := ""
  queued : Nat := 0

/-- The entry of a key. -/
def look {α β : Type} [BEq α] (l : List (α × β)) (k : α) : Option β := l.lookup k

/-- The list without the key `k`. -/
def del {α β : Type} [BEq α] (l : List (α × β)) (k : α) : List (α × β) := l.filter (!·.1 == k)

/-- The list with the value `v` for the key `k`. (The order of the attributes of an element is
    implementation-defined.) -/
def put {α β : Type} [BEq α] (l : List (α × β)) (k : α) (v : β) : List (α × β) := del l k ++ [(k, v)]

/-- setAttribute (`x`: setAttributeNS with the XLink namespace). -/
def Dom.setA (d : Dom V) (x : Bool) (n s : String) : Dom V := { d with attrs := put d.attrs (x, n) s }

/-- removeAttribute. -/
def Dom.delA (d : Dom V) (n : String) : Dom V := { d with attrs := del d.attrs (false, n) }

/-- removeAttribute of an attribute in the XLink namespace. -/
def Dom.delX (d : Dom V) (n : String) : Dom V := { d with attrs := del d.attrs (true, n) }

/-- What the attributes of an element depend on besides the attribute itself: its namespace, its local name,
    the text of its `type` attribute (`textarea` for a `textarea`); whether it is a `textarea` with content, a
    custom element, has an attribute written `value` that is text-only, and an attribute written `checked` without a value. -/
structure Tag where
  ns : Ns
  name : String
  type : String
  content : Bool
  custom : Bool
  hasValue : Bool
  hasChecked : Bool
deriving Repr, DecidableEq, Inhabited

/-- Whether the value of the element is a state of its own (`textarea`, and `input` with such a type). -/
def Tag.own (I : Idl) (T : Tag) : Bool := T.name == "textarea" || I.ownValue T.type

/-- Assign a property of an element (`PKind`). -/
def setProp (C : ACtx V) (I : Idl) (T : Tag) (p : String) (v : V) (d : Dom V) : R V (Dom V) :=
  match I.kind T.ns T.name p with
  | .none | .own => pure { d with props := put d.props p v }
  | .bool a => pure (if C.truthy v then d.setA false a "" else d.delA a)
  | .str a => do pure (d.setA false a (← C.toStr v))
  | .num a => do pure (d.setA false a (← C.toDouble v))
  | .flag a y n => pure (d.setA false a (if C.truthy v then y else n))
  | .value => do
    let s ← C.toStr v
    pure (if T.own I then { d with value := some s } else d.setA false "value" s)
  | .checked => pure { d with checked := some (C.truthy v) }
  | .defaultValue => do
    let s ← C.toStr v
    pure (if T.name == "textarea" then { d with text := s } else d.setA false "value" s)
  | .defaultChecked => pure (if C.truthy v then d.setA false "checked" "" else d.delA "checked")

/-- The `defaultValue` property of an `input` or a `textarea`. -/
def Dom.defaultOf (d : Dom V) (T : Tag) : String :=
  if T.name == "textarea" then d.text else (look d.attrs (false, "value")).getD ""

/-- The `value` property of an `input` or a `textarea` whose value is a state of its own. -/
def Dom.valueOf (d : Dom V) (I : Idl) (T : Tag) : String := I.sanitize T.type (d.value.getD (d.defaultOf T))

/-- The `defaultChecked` property. -/
def Dom.defaultCheckedOf (d : Dom V) : Bool := (look d.attrs (false, "checked")).isSome

/-- The `checked` property. -/
def Dom.checkedOf (d : Dom V) : Bool := d.checked.getD d.defaultCheckedOf

/-! ## Names (sec-attribute-value-evaluation) -/

/-- The alias table: from the lowercased name to the property. -/
def aliases : List (String × String) :=
  [("formnovalidate", "formNoValidate"), ("ismap", "isMap"), ("nomodule", "noModule"),
   ("playsinline", "playsInline"), ("readonly", "readOnly"), ("defaultvalue", "defaultValue"),
   ("defaultchecked", "defaultChecked"), ("srcobject", "srcObject"), ("novalidate", "noValidate"),
   ("allowfullscreen", "allowFullscreen"), ("disablepictureinpicture", "disablePictureInPicture"),
   ("disableremoteplayback", "disableRemotePlayback")]

/-- The boolean attribute names. -/
def booleanNames : List String :=
  ["allowfullscreen", "async", "autofocus", "autoplay", "checked", "controls", "default", "defer",
   "disabled", "disablepictureinpicture", "disableremoteplayback", "formnovalidate",
   "indeterminate", "inert", "ismap", "loop", "multiple", "muted", "nomodule", "novalidate",
   "open", "playsinline", "readonly", "required", "reversed", "seamless", "selected",
   "webkitdirectory"]

/-- The property attribute names. -/
def propNames : List String := booleanNames ++ aliases.map (·.2) ++ ["value", "volume"]

/-- The name of an attribute in the DOM: ASCII-lowercased on an element that is neither an SVG nor a MathML
    element, and as written on those (attr.runtime.case). -/
def domName (ns : Ns) (n : String) : String := if ns = .html then n.toLower else n

/-- The attribute name used at runtime: `domName`, mapped through the alias table on an element that is
    neither an SVG nor a MathML element. -/
def runName (ns : Ns) (n : String) : String :=
  if ns = .html then (aliases.lookup n.toLower).getD n.toLower else n

/-! ## Attributes -/

/-- An attribute of a start tag: its name as written, and its value (`Lower.avalOf` of the written value). -/
abbrev Item := String × AVal

/-- The attributes of a start tag (sec-attributes-syntax). -/
def itemsOf (as : List AttrItem) : List Item := as.filterMap fun a => match a with
  | .attribute a => some (a.name, Lower.avalOf a.value)
  | _ => none

/-- The facts of an element with the given attributes and content (sec-attribute-runtime-client,
    sec-custom-element-data, sec-applyattribute step 9). -/
def Tag.of (ns : Ns) (name : String) (content : Bool) (items : List Item) : Tag where
  ns := ns
  name := name
  type := if name == "textarea" then name else (items.findSome? fun i => match i.2 with
    | .text s => if i.1.toLower = "type" then some s.toLower else .none
    | _ => .none).getD "text"
  content := content
  custom := ns == .html && (name.toList.contains '-' || items.any fun i => i.1 == "is")
  hasValue := items.any fun i => i.1 == "value" && (match i.2 with | .text _ => true | _ => false)
  hasChecked := items.any fun i => i.1 == "checked" && (match i.2 with | .bool => true | _ => false)

/-- Whether an attribute is static: a text-only value or no value. -/
def isStatic : AVal → Bool
  | .bool | .text _ => true
  | _ => false

/-- Whether an attribute is an event attribute (sec-applyattribute step 2, sec-iseventattribute): its name as
    written starts with `on`, the name `on` included, and its value is an expression. -/
def isEvent (n : String) (v : AVal) : Bool :=
  n.startsWith "on" && (match v with | .expr _ => true | _ => false)

/-- How an attribute is applied: `template` sets the content attribute of a static attribute; the others are
    the steps of ApplyAttribute (sec-applyattribute): `other` step 1, `event` step 2, `custom` step 3,
    `autofocus` step 4, `muted` step 5, `select` and `value` step 6, `checked` step 7, `selected` step 8,
    `keepValue` and `keepChecked` step 9.a, `prop` steps 9.b and 10, `xlink` steps 11 and 12, `plain` steps 11, 13 and 14. -/
inductive Route where
  | template
  | other
  | event
  | custom
  | autofocus
  | muted
  | select
  | value
  | checked
  | selected
  | keepValue
  | keepChecked
  | prop (p : String)
  | xlink (n : String)
  | plain (n : String)
deriving Repr, DecidableEq

/-- The names that a static attribute applies with ApplyAttribute when it is written exactly so
    (attr.runtime.static-name-exact). -/
def exactNames : List String := ["autofocus", "muted", "defaultValue", "defaultChecked"]

/-- Whether a static attribute is set as a content attribute without ApplyAttribute
    (sec-attribute-runtime-client). -/
def asContent (T : Tag) (n : String) : Bool :=
  !T.custom && !exactNames.contains n && !(T.name == "textarea" && runName T.ns n == "value") &&
    !(decide (T.ns = .html) && T.name == "select" && n.toLower == "defaultvalue")

/-- The steps of ApplyAttribute from step 4 on, for the runtime name `p` (sec-applyattribute). -/
def routeOf (T : Tag) (p : String) : Route :=
  if p = "autofocus" then .autofocus
  else if p = "muted" then .muted
  else if p = "value" then (if T.name = "select" then .select else .value)
  else if p = "checked" then .checked
  else if p = "selected" then .selected
  else if p = "defaultValue" then
    (if T.name = "select" then .select
     else if T.hasValue || (T.name == "textarea" && T.content) then .keepValue else .prop p)
  else if p = "defaultChecked" then (if T.hasChecked then .keepChecked else .prop p)
  else if p ∈ propNames then .prop p
  else if p.startsWith "xlink:" then .xlink p
  else .plain p

/-- How the attribute written `n` with the value `v` is applied (sec-attribute-runtime-client,
    sec-applyattribute). A static `defaultvalue` of a `select` is applied as a `defaultValue` attribute
    (html.select.default-value). -/
def route (T : Tag) (i : Item) : Route :=
  if runName T.ns i.1 = "class" ∨ runName T.ns i.1 = "style" then .other
  else if isStatic i.2 && asContent T i.1 then .template
  else if isEvent i.1 i.2 then .event
  else if T.custom then .custom
  else routeOf T (runName T.ns i.1)

/-- Whether an attribute is evaluated and applied by `create` and `update`. -/
def Route.dynamic : Route → Bool
  | .template | .other | .event | .custom | .select => false
  | _ => true

/-- Whether an element has a property setter of a name on its prototype chain below `Element.prototype`
    (sec-applyattribute step 13), other than the three excluded names. -/
def hasSetter (I : Idl) (T : Tag) (n : String) : Bool :=
  I.kind T.ns T.name n != .none && !["innerHTML", "textContent", "innerText"].contains n

/-- Steps 4 to 14 of ApplyAttribute for the evaluated value `v` (sec-applyattribute). Step 6.b, which skips a
    nullish `value` at the first application, is in `kept`. -/
def apply (C : ACtx V) (I : Idl) (T : Tag) (r : Route) (v : V) (d : Dom V) : R V (Dom V) :=
  match r with
  | .template | .other | .event | .custom | .select => pure d
  | .autofocus =>
    if C.truthy v then do
      let d ← setProp C I T "autofocus" C.true_ d
      pure { d with queued := d.queued + 1 }
    else pure d
  | .muted => setProp C I T "muted" v d
  | .value => setProp C I T "value" (if C.nullish v then C.ofString "" else v) d
  | .checked => setProp C I T "checked" v d
  | .selected =>
    pure (if C.truthy v then (if (look d.attrs (false, "selected")).isSome then d else d.setA false "selected" "")
      else d.delA "selected")
  | .keepValue => do
    -- the current value is read before and assigned after the default value
    let d' ← setProp C I T "defaultValue" v d
    if I.kind T.ns T.name "value" = .value then
      pure (if T.own I then { d' with value := some (d.valueOf I T) }
        else d'.setA false "value" ((look d.attrs (false, "value")).getD ""))
    else pure d'
  | .keepChecked => do
    let d' ← setProp C I T "defaultChecked" v d
    pure (if I.kind T.ns T.name "checked" = .checked then { d' with checked := some d.checkedOf } else d')
  | .prop p => setProp C I T p v d
  | .xlink n => if C.nullish v then pure (d.delX n) else do pure (d.setA true n (← C.toStr v))
  | .plain n =>
    if C.nullish v then pure (d.delA n)
    else if (C.string? v).isNone && hasSetter I T n then setProp C I T n v d
    else do pure (d.setA false n (← C.toStr v))

/-! ## Creation and updates -/

/-- The key of a static content attribute: its name (`domName`), in the XLink namespace for a name that the
    HTML parser puts there on an SVG or MathML element. -/
def templateKey (I : Idl) (T : Tag) (n : String) : Key := (!decide (T.ns = .html) && I.foreign n, domName T.ns n)

/-- The text of a static attribute: the empty String without a value (attr.runtime.static). -/
def staticText : AVal → String
  | .text s => s
  | _ => ""

/-- The attributes that the HTML of the template gives the element: of two with the same key the first one
    stays, as in the HTML parser. -/
def templateAttrs (I : Idl) (T : Tag) (items : List Item) : List (Key × String) :=
  items.foldl (fun l i => if route T i = .template ∧ (look l (templateKey I T i.1)).isNone
    then l ++ [(templateKey I T i.1, staticText i.2)] else l) []

/-- The element of the template: its static attributes and its text. -/
def template (I : Idl) (T : Tag) (items : List Item) (text : String) : Dom V :=
  { attrs := templateAttrs I T items, text := text }

/-- The attributes that `create` and `update` evaluate, in source order. -/
def dyn (T : Tag) (items : List Item) : List Item := items.filter fun i => (route T i).dynamic

/-- Whether an attribute is not applied again: its value is SameValue to the previous one
    (attr.runtime.update). -/
def unchanged (C : ACtx V) (old : Option V) (v : V) : Bool := match old with
  | .none => false
  | some o => C.sameValue o v

/-- Whether the evaluated value `v` of an attribute with the route `r` leaves the element as it is: it is
    SameValue to the previous one (attr.runtime.update), or it is the first value of a `value` attribute and is
    undefined or null (sec-applyattribute step 6.b). -/
def kept (C : ACtx V) (r : Route) (old : Option V) (v : V) : Bool :=
  unchanged C old v || (old.isNone && decide (r = .value) && C.nullish v)

/-- Apply the value `v` of an attribute unless it is `kept`. -/
def step (C : ACtx V) (I : Idl) (T : Tag) (i : Item) (old : Option V) (v : V) (d : Dom V) : R V (Dom V) :=
  if kept C (route T i) old v then pure d else apply C I T (route T i) v d

/-- Evaluate the attributes and apply, in source order, those whose value is not SameValue to the previous
    value; gives the values and the element (sec-attribute-runtime-client). -/
def steps (C : ACtx V) (I : Idl) (T : Tag) (sc : Scope V) : List Item → List V → Dom V → R V (List V × Dom V)
  | [], _, d => pure ([], d)
  | i :: is, olds, d => do
    let v ← attrValue C.toRCtx sc i.2
    let d ← step C I T i olds.head? v d
    let (vs, d) ← steps C I T sc is olds.tail d
    pure (v :: vs, d)

/-- An element with the previous evaluated values of its attributes `dyn`. -/
structure Live (V : Type) where
  vals : List V
  dom : Dom V

/-- The creation of an element (sec-attribute-runtime-client). -/
def create (C : ACtx V) (I : Idl) (T : Tag) (items : List Item) (text : String) (sc : Scope V) : R V (Live V) := do
  let (vs, d) ← steps C I T sc (dyn T items) [] (template I T items text)
  pure ⟨vs, d⟩

/-- The run of the `render` effect of the attributes in a new scope (attr.runtime.update). -/
def update (C : ACtx V) (I : Idl) (T : Tag) (items : List Item) (sc : Scope V) (L : Live V) : R V (Live V) := do
  let (vs, d) ← steps C I T sc (dyn T items) L.vals L.dom
  pure ⟨vs, d⟩

/-! ## Reachable states -/

/-- The parts of the state of an element. -/
inductive Slot where
  | attr (k : Key)
  | prop (p : String)
  | value
  | checked
  | text
  | queue
deriving Repr, DecidableEq

/-- A change of an element that does not come from its attributes: the user edits a value, checks a control,
    opens a `details` element, or a script changes a content attribute or a property. -/
inductive Edit (V : Type) where
  | value (s : String)
  | checked (b : Bool)
  | attr (k : Key) (s : Option String)
  | prop (p : String) (v : V)

/-- The part that an edit changes. -/
def Edit.slot : Edit V → Slot
  | .value _ => .value
  | .checked _ => .checked
  | .attr k _ => .attr k
  | .prop p _ => .prop p

/-- Perform an edit. -/
def edit (x : Edit V) (d : Dom V) : Dom V := match x with
  | .value s => { d with value := some s }
  | .checked b => { d with checked := some b }
  | .attr k (some s) => { d with attrs := put d.attrs k s }
  | .attr k .none => { d with attrs := del d.attrs k }
  | .prop p v => { d with props := put d.props p v }

/-- The states of an element after its creation, any number of updates, and edits of parts other than `S`;
    with the scope of the last evaluation. -/
inductive Reach (C : ACtx V) (I : Idl) (T : Tag) (items : List Item) (text : String) (S : List Slot) :
    Scope V → Live V → Prop
  | create {sc L} : create C I T items text sc = .ok L → Reach C I T items text S sc L
  | update {sc sc' L L'} : Reach C I T items text S sc L → update C I T items sc' L = .ok L' →
      Reach C I T items text S sc' L'
  | edit {sc L} (x : Edit V) : Reach C I T items text S sc L → x.slot ∉ S →
      Reach C I T items text S sc { L with dom := edit x L.dom }

/-! ## Focus (attr.runtime.autofocus) -/

/-- The microtasks of step 4 of ApplyAttribute that the elements of a page have queued, as the positions of the
    elements: the elements are created in document order. -/
def tasks (ds : List (Dom V)) : List Nat :=
  (ds.zipIdx).flatMap fun p => List.replicate p.1.queued p.2

/-- One microtask: the element is focused if the active element is the body (none), and it is focusable. -/
def focusTask (focusable : Nat → Bool) (active : Option Nat) (i : Nat) : Option Nat :=
  if active.isNone && focusable i then some i else active

/-- The active element after the microtasks (sec-applyattribute step 4). -/
def settle (focusable : Nat → Bool) (active : Option Nat) (ds : List (Dom V)) : Option Nat :=
  (tasks ds).foldl (focusTask focusable) active

end SvelteRender.Pkg02Markup09
