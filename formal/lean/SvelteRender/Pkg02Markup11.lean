/-
  Annex D.6 (SvelteRender), work package 02-markup-11: the `class` and `style` attributes of a regular element
  without `class:` and `style:` directives on the client (sec-class-attribute, sec-style-attribute).

  `SvelteRender/Attrs.lean` keeps the class of an element as a list of tokens. Here an element (`El`) has its
  `class` content attribute as a String or none, and its inline style as a declaration block or none, with what
  the runtime remembers of the last run (`ClassEl`, `StyleEl` of the packages 14-element-directives-03 and -04).

  * `Shape` is what ToClassValue and ToClassAttribute distinguish of a JavaScript value, and `Vals` are the
    operations on values; `Vals.ofOracle` takes them from a runtime oracle.
  * `clsx` is Clsx (sec-toclassvalue) as a computation, with a bound on the nesting of arrays that ends it with an
    error of the model; the relation `Clsx` is the operation without a bound (`Pkg02Markup11Clsx.lean`).
  * `classOf` and `styleOf` are the class String and the style String of a start tag in a scope.
  * `create`, `hydrate` and `update` are the creation of an element, its hydration from the attributes that the
    server HTML gave it, and a run of its `render` effect; `Reach` are the states that they reach.

  The theorems that state the requirements are in `Pkg02Markup11Reqs.lean`.
-/
import SvelteRender.Pkg14ElementDirectives03
import SvelteRender.Pkg14ElementDirectives04
import SvelteRender.BindEventsExtMarkup
import SvelteRender.Lower
import SvelteRender.Oracle

namespace SvelteRender.Pkg02Markup11

open SvelteCore
open SvelteRender.Lower (avalOf)
open SvelteRender.BindEventsExt.Markup (lastOf)
open SvelteRender.Pkg14ElementDirectives03 (ClassEl writeOf written)
open SvelteRender.Pkg14ElementDirectives04 (Css StyleEl setStyle rewrite)

variable {V : Type}

/-! ## Values -/

/-- What ToClassValue, Clsx and ToClassAttribute distinguish (sec-toclassvalue, sec-toclassattribute): undefined
    and null; Strings and Numbers; the other primitive values; functions; arrays with their elements; the other
    objects with the properties that a `for-in` statement enumerates, in order, with their values. -/
inductive Shape (V : Type) where
  | nullish
  | text
  | prim
  | fn
  | arr (xs : List V)
  | obj (es : List (String × V))
deriving Repr

/-- The operations on JavaScript values that the two attributes need besides `RCtx`: `shape`; `str`, the String
    `'' + v` (ToString(ToPrimitive(v)), sec-toclassattribute step 1); `own`, the own enumerable properties of a
    spread value (sec-applyspreadattributes step 2.a); `direct`, whether an expression is a literal, a template
    literal or a binary expression, whose value is not converted with ToClassValue (sec-toclassattribute); and
    `depth`, the bound of `clsx`. -/
structure Vals (V : Type) extends RCtx V where
  shape : V → R V (Shape V)
  str : V → R V String
  own : V → R V (List (String × V))
  direct : Js → Bool
  depth : Nat

/-- The facts of ECMA-262 about these operations that the theorems use. -/
structure Laws (C : Vals V) : Prop where
  /-- A String is a String. -/
  shape_ofString : ∀ s, C.shape (C.ofString s) = .ok .text
  shape_string : ∀ v s, C.string? v = some s → C.shape v = .ok .text
  string_ofString : ∀ s, C.string? (C.ofString s) = some s
  /-- ToString of a String is the String. -/
  str_string : ∀ v s, C.string? v = some s → C.str v = .ok s
  text_string : ∀ v s, C.string? v = some s → C.text v = .ok s
  /-- Undefined and null are the nullish values. -/
  nullish_shape : ∀ v sh, C.shape v = .ok sh → (C.nullish v = true ↔ sh = .nullish)
  /-- ToString(true) is "true". -/
  shape_true : C.shape C.true_ = .ok .prim
  str_true : C.str C.true_ = .ok "true"

/-- The shape of a value for a runtime oracle (sec-annex-d-render-javascript). -/
def shapeOf {H : Type} (O : JsOracle V H) (E : Env V H) (v : V) : R V (Shape V) := runO E (do
  let heap ← (host (V := V) (H := H) []).getHeap
  match O.typeOf v with
  | .undefined | .null => pure .nullish
  | .string | .number => pure .text
  | .object =>
    if O.isCallable heap v then pure .fn
    else if O.isArray heap v then do pure (.arr (← O.listFromArrayLike (host []) v))
    else do pure (.obj (← O.ownEntries (host []) v))
  | _ => pure .prim)

/-- The operations taken from a runtime oracle. The oracle has no operation for `for-in`, which also enumerates
    the inherited properties, and none for ToPrimitive with the default hint, so this instance is for objects
    whose prototypes have no enumerable property and whose `valueOf` is that of `Object.prototype`. -/
def Vals.ofOracle {H : Type} (O : JsOracle V H) (E : Env V H) (direct : Js → Bool) (depth : Nat) : Vals V :=
  { ctxOf O E with
    shape := shapeOf O E
    str := fun v => runO E (O.toStr (host []) v)
    own := fun v => runO E (O.ownEntries (host []) v)
    direct := direct
    depth := depth }

/-! ## The class String -/

/-- The parts of a class String that are not empty, joined with single spaces (sec-toclassvalue, Clsx). -/
def joined (ps : List String) : String := " ".intercalate ps

/-- The keys of the properties with a truthy value, in property order (sec-toclassvalue, Clsx step 3). -/
def truthyKeys (C : RCtx V) (es : List (String × V)) : List String :=
  (es.filter fun e => C.truthy e.2).map (·.1)

/-- The String that Clsx step 3 builds from the keys of the truthy properties: a space comes before a key only if the
    String is not empty yet (step 3.b.i), so an empty key before the first other key adds none (`keysText_eq`). -/
def keysText (ks : List String) : String := ks.foldl (fun s k => (if s = "" then s else s ++ " ") ++ k) ""

/-- Clsx(value) (sec-toclassvalue). The first argument bounds the nesting of arrays: a deeper array is outside the
    model. -/
def clsx (C : Vals V) : Nat → V → R V String
  | 0, _ => throw (.model "arrays nested too deeply in a class value")
  | n + 1, v => do
    match ← C.shape v with
    | .text => C.text v
    | .arr xs => do
      let ps ← mapR (fun x => if C.truthy x then clsx C n x else pure "") xs
      pure (joined (ps.filter (· ≠ "")))
    | .obj es => pure (keysText (truthyKeys C.toRCtx es))
    | _ => pure ""

/-- The String of a class value (sec-toclassvalue, sec-toclassattribute step 1): when `conv`, an object that is no
    function is converted with Clsx; undefined and null give the empty String and every other value `'' + v`. -/
def classString (C : Vals V) (conv : Bool) (v : V) : R V String := do
  match ← C.shape v with
  | .nullish => pure ""
  | .arr _ | .obj _ => if conv then clsx C C.depth v else C.str v
  | _ => C.str v

/-- Step 2 of ToClassAttribute (sec-toclassattribute): the empty String is no attribute. -/
def attrOf (s : String) : Option String := if s = "" then none else some s

/-- Whether the value of a `class` attribute is converted with ToClassValue (sec-toclassattribute): an unquoted
    expression value that is not a literal, a template literal or a binary expression. -/
def converts (C : Vals V) : AttrValue → Bool
  | .expression e _ _ => !C.direct e
  | _ => false

/-- The class String of a `class` attribute of an element without a spread attribute (sec-class-attribute):
    without a value the empty attribute, a static text itself and none if it is empty (attr.class.static-empty),
    and otherwise ToClassAttribute of the value. -/
def classAttr (C : Vals V) (sc : Scope V) (a : AttrValue) : R V (Option String) :=
  match avalOf a with
  | .bool => pure (some "")
  | .text s => pure (attrOf s)
  | v => do
    let w ← attrValue C.toRCtx sc v
    let s ← classString C (converts C a) w
    pure (attrOf s)

/-- The style String of a `style` attribute (sec-style-attribute). -/
def styleAttr (C : Vals V) (sc : Scope V) (a : AttrValue) : R V (Option String) := styleBase C.toRCtx sc (avalOf a)

/-! ## Start tags -/

/-- Whether an item is a spread attribute (sec-spread-attributes). -/
def isSpread : AttrItem → Bool
  | .spread _ _ => true
  | _ => false

/-- The value of the attribute with the name `n` (two attributes of one name are an early error, attr.duplicate). -/
def attrNamed (n : String) (items : List AttrItem) : Option AttrValue :=
  items.findSome? fun i => match i with
    | .attribute a => if a.name = n then some a.value else none
    | _ => none

/-- The attributes and spread properties of a start tag with their values, in source order
    (sec-applyspreadattributes step 2); an attribute without a value has the value true (step 2.b). -/
def merged (C : Vals V) (sc : Scope V) : List AttrItem → R V (List (String × V))
  | [] => pure []
  | .attribute a :: is => do
    let v ← attrValue C.toRCtx sc (avalOf a.value)
    let rest ← merged C sc is
    pure ((a.name, v) :: rest)
  | .spread e _ :: is => do
    let v ← C.eval sc e
    let ps ← C.own v
    let rest ← merged C sc is
    pure (ps ++ rest)
  | _ :: is => merged C sc is

/-- The class String of the last `class` value of the merged object (attr.class.spread): ToClassAttribute of
    ToClassValue of it. -/
def mergedClass (C : Vals V) : Option V → R V (Option String)
  | none => pure none
  | some v => do
    let s ← classString C true v
    pure (attrOf s)

/-- The style String of the last `style` value of the merged object. -/
def mergedStyle (C : Vals V) : Option V → R V (Option String)
  | none => pure none
  | some v => styleBaseV C.toRCtx v

/-- **The class String of a start tag in the scope `sc`**, none when there is no `class` attribute
    (sec-class-attribute). It does not look at directives: these definitions are for start tags without `class:`
    and `style:` directives. -/
def classOf (C : Vals V) (sc : Scope V) (items : List AttrItem) : R V (Option String) :=
  if items.any isSpread then do
    let ps ← merged C sc items
    mergedClass C (lastOf ps "class")
  else match attrNamed "class" items with
    | none => pure none
    | some a => classAttr C sc a

/-- **The style String of a start tag in the scope `sc`**, none when there is no `style` attribute
    (sec-style-attribute). -/
def styleOf (C : Vals V) (sc : Scope V) (items : List AttrItem) : R V (Option String) :=
  if items.any isSpread then do
    let ps ← merged C sc items
    mergedStyle C (lastOf ps "style")
  else match attrNamed "style" items with
    | none => pure none
    | some a => styleAttr C sc a

/-- Whether a value is static: text-only or absent. -/
def isStatic (a : AttrValue) : Bool := match avalOf a with
  | .bool | .text _ => true
  | _ => false

/-- Whether the attribute `n` is part of the template (sec-attribute-runtime-client): there is no spread attribute,
    and the attribute is static or absent. The runtime does not write it. -/
def inTemplate (n : String) (items : List AttrItem) : Bool :=
  !items.any isSpread && (match attrNamed n items with
    | none => true
    | some a => isStatic a)

/-! ## The element and the runs of its effects -/

/-- An element: its `class` content attribute and its inline style, with what the runtime remembers of its last
    writes. -/
structure El where
  cls : ClassEl
  sty : StyleEl := {}

/-- One write of the class String `c` (sec-class-attribute): nothing when it is that of the last run; otherwise the
    attribute is removed for null (attr.class.nullish), and else written, with `className` in the HTML namespace
    and with setAttribute in the others (attr.class.svg). -/
def writeClass (el : ClassEl) (c : Option String) : ClassEl :=
  if el.cache = some c then el
  else { el with
    attr := match c with
      | none => none
      | some s => written el.ns (writeOf el.ns) el.attr s
    cache := some c }

/-- The class of an element whose `class` content attribute is `a` before the runtime attaches to it. -/
def classFrom (ns : Ns) (a : Option String) : ClassEl := { ns := ns, attr := a }

/-- The inline style of an element whose `style` content attribute has the text `a`: its parse as a declaration
    block (the HTML parser and `cssText` parse it in the same way). -/
def styleFrom (css : Css) (a : Option String) : StyleEl := { attr := rewrite css a [] }

/-- The creation of an element in the namespace `ns` (sec-attribute-runtime-client): the attributes of the template,
    and one run for the others. -/
def create (C : Vals V) (css : Css) (ns : Ns) (sc : Scope V) (items : List AttrItem) : R V El := do
  let c ← classOf C sc items
  let s ← styleOf C sc items
  pure {
    cls := if inTemplate "class" items then classFrom ns c else writeClass (classFrom ns none) c
    sty := if inTemplate "style" items then styleFrom css s else setStyle css {} s [] }

/-- The hydration of an element whose `class` and `style` attributes in the server HTML are `a` and `b`: an
    attribute of the template is not looked at; for another one the attribute of the DOM is written if it is not
    the text that the client computes (hydrate.attribute.repair). -/
def hydrate (C : Vals V) (css : Css) (ns : Ns) (sc : Scope V) (items : List AttrItem) (a b : Option String) :
    R V El := do
  let c ← classOf C sc items
  let s ← styleOf C sc items
  pure {
    cls := if inTemplate "class" items then classFrom ns a
      else if a = c then { classFrom ns a with cache := some c }
      else writeClass (classFrom ns a) c
    sty := if inTemplate "style" items then styleFrom css b
      else if b = s then { styleFrom css b with cache := some (s, []) }
      else setStyle css (styleFrom css b) s [] }

/-- A run of the `render` effect of the attributes in a new scope (attr.class.update, attr.style.update). -/
def update (C : Vals V) (css : Css) (sc : Scope V) (items : List AttrItem) (el : El) : R V El := do
  let c ← classOf C sc items
  let s ← styleOf C sc items
  pure {
    cls := if inTemplate "class" items then el.cls else writeClass el.cls c
    sty := if inTemplate "style" items then el.sty else setStyle css el.sty s [] }

/-- The states of an element after its creation or hydration and any number of updates, with the scope of the last
    run. The server HTML of a hydrated element has the template attributes that the client would create
    (`SvelteSSR.Pkg02Markup11.server_hydrates`); its other attributes are arbitrary. -/
inductive Reach (C : Vals V) (css : Css) (ns : Ns) (items : List AttrItem) : Scope V → El → Prop
  | create {sc el} : create C css ns sc items = .ok el → Reach C css ns items sc el
  | hydrate {sc a b el} : (inTemplate "class" items = true → classOf C sc items = .ok a) →
      (inTemplate "style" items = true → styleOf C sc items = .ok b) →
      hydrate C css ns sc items a b = .ok el → Reach C css ns items sc el
  | update {sc sc' el el'} : Reach C css ns items sc el → update C css sc' items el = .ok el' →
      Reach C css ns items sc' el'

end SvelteRender.Pkg02Markup11
