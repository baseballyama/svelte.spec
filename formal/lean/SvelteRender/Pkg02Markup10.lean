/-
  Annex D.6 (SvelteRender), work package 02-markup-10: spread attributes on the client
  (sec-spread-attributes, sec-applyspreadattributes), on the elements with DOM properties of
  `Pkg02Markup09.lean`.

  `UnifySpread.lean` computes the operations that ApplySpreadAttributes performs. Here they change an element
  (`Dom`): the assignment of a property changes the content attribute that it reflects, the value and the
  checkedness of a form control have their defaults, and `class` and `style` are applied.

  * `itemsValue` evaluates the attributes and spread attributes of a start tag in source order (steps 1 and 2);
    `merge` and `withRemoved` (`BindEventsExtMarkup.lean`) are the merged object and step 3;
  * `order` is step 5 (`type` before the other keys on an `input` with a `value`);
  * `step6` is step 6 for one key, `spreadApply` the whole operation;
  * `Reach` are the states of an element after any number of applications and changes by the user or a script.

  Cases in which the reference implementation deviates from these steps (Annex F, sec-annex-f-spread-function,
  sec-annex-f-spread-empty-boolean, sec-annex-f-spread-value-removed, sec-annex-f-spread-input-default):

  * a function value of a key that is no event handler is not applied at all (step 6.a, attr.spread.skipped);
  * a String value of `autofocus` and of `selected` on an `option`, also the empty String, makes the attribute
    present (steps 6.f and 6.h, attr.spread.boolean-string);
  * a `value` or `checked` that both merged objects have with SameValue values is not applied again, also when it is
    undefined or null (step 6.c, attr.spread.input-clear).

  Outside this model: custom elements (`SvelteElements`), event handlers (12-events), the selection of a
  `select`, and a change of the `type` of an `input` after its creation (`Tag.type` is fixed).
  The theorems are in `Pkg02Markup10Step.lean` and `Pkg02Markup10Reqs.lean`.
-/
import SvelteRender.Pkg02Markup09Thm
import SvelteRender.UnifySpread

namespace SvelteRender.Pkg02Markup10

open SvelteCore SvelteRender.Pkg02Markup09
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas lastOf)

variable {V : Type}

/-! ## Values -/

/-- The operations on JavaScript values that spread attributes need besides `ACtx`: the value null, whether a
    value is a function, and the own enumerable String-keyed properties of a value (as of object spread). -/
structure SCtx (V : Type) extends ACtx V where
  null : V
  isFn : V → Bool
  props : V → R V (Obj V)

/-- The facts of ECMA-262 and of ToClassAttribute (sec-toclassattribute) that the theorems use. -/
structure SLaws (C : SCtx V) : Prop extends Laws C.toACtx where
  nullish_null : C.nullish C.null = true
  nullish_undefined : C.nullish C.undefined = true
  isUndefined_undefined : C.isUndefined C.undefined = true
  /-- undefined and null are falsy, and no Strings and no functions. -/
  truthy_nullish : ∀ v, C.nullish v = true → C.truthy v = false
  string_nullish : ∀ v, C.nullish v = true → C.string? v = none
  fn_nullish : ∀ v, C.nullish v = true → C.isFn v = false
  fn_string : ∀ v, C.isFn v = true → C.string? v = none
  /-- undefined and null have no class (steps 1 and 2 of ToClassAttribute). -/
  class_nullish : ∀ b v, C.nullish v = true → C.classOf b v = .ok none

/-! ## The merged object (steps 1 to 3 and 5) -/

/-- An attribute or a spread attribute of a start tag. -/
inductive SItem where
  | attr (name : String) (v : AVal)
  | spread (e : Js)
deriving Repr, BEq

/-- Steps 1 and 2: the names and values of the attributes and of the properties of the spread objects, in source
    order. `spreadOf` evaluates the expression of a spread attribute and reads the properties of the object. -/
def itemsValue (C : SCtx V) (spreadOf : Js → R V (Obj V)) (sc : Scope V) : List SItem → R V (Obj V)
  | [] => pure []
  | .attr n v :: is => do
    let w ← attrValue C.toRCtx sc v
    let r ← itemsValue C spreadOf sc is
    pure ((n, w) :: r)
  | .spread e :: is => do
    let o ← spreadOf e
    let r ← itemsValue C spreadOf sc is
    pure (o ++ r)

/-- The evaluation of a spread expression in a scope. -/
def spreadIn (C : SCtx V) (sc : Scope V) (e : Js) : R V (Obj V) := do C.props (← C.eval sc e)

/-- Step 5: on an `input` whose merged object has a `type` and a `value`, `type` is applied first
    (attr.spread.input-type-first). -/
def order (T : Tag) (next : Obj V) : Obj V :=
  match oget next "type" with
  | some t => if T.name = "input" ∧ ohas next "value" = true then
      ("type", t) :: next.filter (fun p => !p.1 == "type") else next
  | none => next

/-! ## Step 6 -/

/-- Whether the element is a form control with a value and a default value. -/
def ctl (T : Tag) : Bool := T.name == "input" || T.name == "textarea"

/-- The keys whose application does nothing in this model: the ones that start with `$$` (step 6.d), event
    handlers and the names that start with another case of `on` (step 6.e), and the selection of a `select`. -/
def silent (T : Tag) (k : String) : Bool :=
  k.startsWith "$$" || Unify.Spread.evKey k || Unify.Spread.otherOnKey k ||
    (T.name == "select" && (k == "value" || runName T.ns k == "defaultValue"))

/-- Whether a key is applied as a default (step 6.l). -/
def isDefault (T : Tag) (k : String) : Bool :=
  runName T.ns k == "defaultValue" || runName T.ns k == "defaultChecked"

/-- The content attribute of a key: its name in the DOM, in the XLink namespace for `xlink:` (step 6.m, step 12
    of ApplyAttribute). -/
def akey (T : Tag) (k : String) : Key := ((domName T.ns k).startsWith "xlink:", domName T.ns k)

/-- Whether a value makes a boolean attribute present that no property reflects: it is truthy or a String
    (attr.spread.boolean-string). -/
def on (C : SCtx V) (v : V) : Bool := C.truthy v || (C.string? v).isSome

/-- Step 6.k.i for `value`: the content attribute is removed while the default value is kept, so that it stays
    what the default value makes it; the value becomes `s`. -/
def setValue (I : Idl) (T : Tag) (s : String) (d : Dom V) : Dom V :=
  if T.own I then { d with value := some s } else d.setA false "value" s

/-- Steps 6.f to 6.m for the key `k` with the value `v` and the previous value `pv`. -/
def act (C : SCtx V) (I : Idl) (T : Tag) (k : String) (v pv : V) (d : Dom V) : R V (Dom V) :=
  if k = "autofocus" then
    if on C v then do
      let d ← setProp C.toACtx I T "autofocus" C.true_ d
      pure { d with queued := d.queued + 1 }
    else pure d
  else if k = "value" ∧ C.nullish v = false then setProp C.toACtx I T "value" v d
  else if T.name = "option" ∧ k = "selected" then
    pure (if on C v then (if (look d.attrs (false, "selected")).isSome then d else d.setA false "selected" "")
      else d.delA "selected")
  else if isDefault T k then setProp C.toACtx I T (runName T.ns k) v d
  else if C.nullish v then
    if k = "value" ∧ ctl T then pure (setValue I T (if C.isUndefined pv then d.defaultOf T else "") d)
    else if k = "checked" ∧ T.name = "input" then
      pure { d with checked := some (C.isUndefined pv && d.defaultCheckedOf) }
    else pure { d with attrs := del d.attrs (akey T k) }
  else if (C.string? v).isNone ∧ hasSetter I T (runName T.ns k) then setProp C.toACtx I T (runName T.ns k) v d
  else do pure { d with attrs := put d.attrs (akey T k) (← C.toStr v) }

/-- The previous value of a key; undefined if the previous object does not have it. -/
def prevOf (C : SCtx V) (prev : Obj V) (k : String) : V := (oget prev k).getD C.undefined

/-- Step 6.c: the value is SameValue to the previous one, and either it is not undefined while the element has the
    attribute, or the previous merged object has the key and it is `value` or `checked`. -/
def skips (C : SCtx V) (T : Tag) (prev : Obj V) (k : String) (v : V) (d : Dom V) : Bool :=
  C.sameValue (prevOf C prev k) v &&
    (!(C.isUndefined v && (look d.attrs (akey T k)).isSome) || (ohas prev k && (k == "value" || k == "checked")))

/-- Step 6 for one key (with step 4 for `class`: ToClassValue is applied to a truthy value). -/
def step6 (C : SCtx V) (I : Idl) (T : Tag) (prev : Obj V) (k : String) (v : V) (d : Dom V) : R V (Dom V) :=
  if silent T k || C.isFn v then pure d
  else if k = "class" then do
    pure (match ← C.classOf (C.truthy v) v with
      | some s => d.setA false "class" s
      | none => d.delA "class")
  else if k = "style" then
    if C.nullish v then pure (d.delA "style") else do pure (d.setA false "style" (← C.toStr v))
  else if T.name = "option" ∧ k = "value" ∧ C.nullish v = true then
    setProp C.toACtx I T "value" (C.ofString "") d
  else if skips C T prev k v d then pure d
  else act C I T k v (prevOf C prev k) d

/-- Step 6 for the keys of the merged object. -/
def run (C : SCtx V) (I : Idl) (T : Tag) (prev : Obj V) : Obj V → Dom V → R V (Dom V)
  | [], d => pure d
  | p :: ps, d => do run C I T prev ps (← step6 C I T prev p.1 p.2 d)

/-- ApplySpreadAttributes (sec-applyspreadattributes) for the evaluated attributes and spread properties `items`:
    the merged object (step 7) and the element. -/
def spreadApply (C : SCtx V) (I : Idl) (T : Tag) (prev : Obj V) (items : Obj V) (d : Dom V) :
    R V (Obj V × Dom V) := do
  let next := withRemoved C.null prev (merge items)
  let d ← run C I T prev (order T next) d
  pure (next, d)

/-! ## Reachable states -/

/-- The states of an element with a spread attribute: its creation (the element has no attributes before the
    first application), any number of applications, and edits of parts other than `S`. The list has the evaluated
    items of the applications, the last one first; the object is the previous merged object. -/
inductive Reach (C : SCtx V) (I : Idl) (T : Tag) (text : String) (S : List Slot) :
    List (Obj V) → Obj V → Dom V → Prop
  | init : Reach C I T text S [] [] { text := text }
  | apply {h prev d items next d'} : Reach C I T text S h prev d →
      spreadApply C I T prev items d = .ok (next, d') → Reach C I T text S (items :: h) next d'
  | edit {h prev d} (x : Edit V) : Reach C I T text S h prev d → x.slot ∉ S →
      Reach C I T text S h prev (edit x d)

/-! ## The effect -/

/-- The function of the `render` effect of the attributes (attr.spread.update): it evaluates the items with the
    reads of their expressions, and those of the properties of the spread objects (`spreadSite`). -/
def itemsRd (C : SCtx V) (site : Js → Rd V (R V V)) (spreadSite : Js → Rd V (R V (Obj V))) :
    List SItem → Rd V (R V (Obj V))
  | [] => .pure (.ok [])
  | .attr n v :: is => Pkg02Markup08.rdBind (valueRd C.toRCtx site v) fun r => match r with
    | .error e => .pure (.error e)
    | .ok w => Pkg02Markup08.rdBind (itemsRd C site spreadSite is) fun r => .pure (r.map ((n, w) :: ·))
  | .spread e :: is => Pkg02Markup08.rdBind (spreadSite e) fun r => match r with
    | .error e => .pure (.error e)
    | .ok o => Pkg02Markup08.rdBind (itemsRd C site spreadSite is) fun r => .pure (r.map (o ++ ·))

end SvelteRender.Pkg02Markup10
