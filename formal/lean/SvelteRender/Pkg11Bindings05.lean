/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: the state of a bound element with separate
  content attributes, properties, type and children, and the steps of one binding on it.

  * `JsOps V`: the operations on JavaScript values that the bindings use. ToString(ToPrimitive(v)) is
    computed from the methods of an object (`toPrimitive`, `textOf`), with the preferred type of the
    `value` setter (String) or none (`v + ""`), and ToBoundNumber from ToNumber (`toBound`).
    `JsOps.toB` is the oracle `BOracle` of `SvelteRender/BindEventsBindings.lean`.
  * `Host V`: what HTML decides: the value sanitization algorithm of each type, the fragment
    parser, `innerText`, and which values are FileLists.
  * `TNode`, `Inst`: the children of an element as a template and as an instance: text, expression
    tags, elements with attributes, blocks. `create` makes an instance, `Inst.update` updates it;
    with `frozen`, the text of an existing expression tag is left alone (bind.content.children-static).
  * `El V`: an element. `El.val` and `El.dflt` are the `value` and `defaultValue` properties,
    `El.checkedness` and `El.dfltChecked` the `checked` and `defaultChecked` properties; `setVal` is
    the setter of the `value` property.
  * `valueEffect`, `valueSetup` (sec-bindvalue), `contentEffect` (sec-bindcontent), `filesEffect`
    (sec-bindfiles).

  The machine that runs them on a page is `SvelteRender/Pkg11Bindings05Page.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.BindEventsExtBindings

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## JavaScript values -/

/-- The preferred type of ToPrimitive (ECMA-262 ToPrimitive): none, or String (bind.content.set). -/
inductive Hint where
  | default
  | string
  deriving DecidableEq, Repr

/-- The methods that OrdinaryToPrimitive calls (ECMA-262 OrdinaryToPrimitive, bind.content.set). -/
inductive Method where
  | valueOf
  | toString
  deriving DecidableEq, Repr

/-- The operations on JavaScript values that the bindings of sec-bind-form-controls and
    sec-bind-contenteditable use, as an oracle: those of `BOracle`, with ToNumber of a String instead
    of ToBoundNumber, and with the parts of ToPrimitive and ToString instead of the String that a
    setter stores: whether a value is an Object, its `@@toPrimitive` method, the result of calling
    `valueOf` and `toString` (none when the property is not callable), and ToString of a primitive
    value (none for a Symbol, for which it throws a TypeError). -/
structure JsOps (V : Type) where
  strictEq : V → V → Bool
  same : V → V → Bool
  sameValueZero : V → V → Bool
  nullish : V → Bool
  toBool : V → Bool
  str : String → V
  bool : Bool → V
  null : V
  undef : V
  toNumber : String → V
  arr : List V → V
  includes : V → V → Bool
  isObject : V → Bool
  exotic : V → Option (Hint → V)
  method : V → Method → Option V
  primString : V → Option String

/-- The order in which OrdinaryToPrimitive tries the methods: `toString` first only for the
    preferred type String (ECMA-262 OrdinaryToPrimitive, bind.content.set). -/
def methodOrder : Hint → List Method
  | .default => [.valueOf, .toString]
  | .string => [.toString, .valueOf]

/-- ToPrimitive (ECMA-262): a primitive value is itself; an object gives the result of its
    `@@toPrimitive` method, which must not be an object, or the first result of its `valueOf` and
    `toString` methods that is not an object; none when a TypeError is thrown (bind.content.set). -/
def toPrimitive (J : JsOps V) (h : Hint) (v : V) : Option V :=
  if !J.isObject v then some v else
  match J.exotic v with
  | some f => if J.isObject (f h) then none else some (f h)
  | none => (methodOrder h).findSome? (fun m =>
      match J.method v m with
      | some r => if J.isObject r then none else some r
      | none => none)

/-- ToString(ToPrimitive(v, h)): the String that a setter with a String type stores (`h` String), or
    the value of `v + ""` (`h` default) (bind.content.set, sec-bindvalue step 5.e); none when it
    throws. -/
def textOf (J : JsOps V) (h : Hint) (v : V) : Option String := (toPrimitive J h v).bind J.primString

/-- ToBoundNumber(s) (sec-bind-value, bind.value.number): null for the empty String, ToNumber(s)
    otherwise. -/
def toBound (J : JsOps V) (s : String) : V := if s = "" then J.null else J.toNumber s

/-- The oracle of `SvelteRender/BindEventsBindings.lean` that these operations give
    (sec-bind-form-controls). -/
def JsOps.toB (J : JsOps V) : BOracle V where
  strictEq := J.strictEq
  same := J.same
  sameValueZero := J.sameValueZero
  nullish := J.nullish
  toBool := J.toBool
  str := J.str
  bool := J.bool
  null := J.null
  domString := fun v => (textOf J .string v).getD ""
  toBoundNumber := toBound J
  arr := J.arr
  includes := J.includes

/-! ## The host -/

/-- A DOM node: a Text node or an element (DOM). -/
inductive DNode where
  | text (s : String)
  | el (tag : String) (attrs : List (String × String)) (kids : List DNode)
  deriving Repr, Inhabited

/-- The property that a content binding binds (sec-bind-contenteditable). -/
inductive CProp where
  | innerHTML
  | innerText
  | textContent
  deriving DecidableEq, Repr

/-- What the HTML and DOM standards decide: the value sanitization algorithm of an input type (for a
    `textarea`, the newline normalization of its API value), the fragment parsing algorithm, the
    `innerText` getter and the fragment that its setter inserts, and whether a value is a
    FileList (sec-bindvalue, sec-bindcontent, sec-bindfiles). -/
structure Host (V : Type) where
  san : String → String → String
  parse : String → List DNode
  innerText : List DNode → String
  textFragment : String → List DNode
  isFileList : V → Bool

mutual
/-- The `textContent` of a node (DOM descendant text content; bind.content.set). -/
def DNode.textContent : DNode → String
  | .text s => s
  | .el _ _ kids => textContents kids
/-- The `textContent` of a list of children (DOM). -/
def textContents : List DNode → String
  | [] => ""
  | k :: ks => k.textContent ++ textContents ks
end

/-- Escapes a String for the HTML fragment serialization algorithm (HTML, "escaping a string"), in
    an attribute value or in text. -/
def escape (attr : Bool) (s : String) : String :=
  String.join (s.toList.map (fun c =>
    if c = '&' then "&amp;" else if c = '\u00a0' then "&nbsp;"
    else if !attr && c = '<' then "&lt;" else if !attr && c = '>' then "&gt;"
    else if attr && c = '"' then "&quot;" else c.toString))

mutual
/-- The HTML fragment serialization of a node (HTML), for elements that are not void. -/
def DNode.html : DNode → String
  | .text s => escape false s
  | .el tag attrs kids =>
    "<" ++ tag ++ String.join (attrs.map (fun a => " " ++ a.1 ++ "=\"" ++ escape true a.2 ++ "\"")) ++ ">" ++
      htmls kids ++ "</" ++ tag ++ ">"
/-- The HTML fragment serialization of the children of an element (`innerHTML`). -/
def htmls : List DNode → String
  | [] => ""
  | k :: ks => k.html ++ htmls ks
end

/-- The value of a content property (sec-bindcontent step 2.b). -/
def getProp (H : Host V) : CProp → List DNode → String
  | .innerHTML, d => htmls d
  | .innerText, d => H.innerText d
  | .textContent, d => textContents d

/-- The children after a content property has been set to `s` (bind.content.set): the String is parsed as
    HTML for `innerHTML`, and inserted as text otherwise. -/
def setProp (H : Host V) : CProp → String → List DNode
  | .innerHTML, s => H.parse s
  | .innerText, s => H.textFragment s
  | .textContent, s => if s = "" then [] else [.text s]

/-! ## Children: templates and instances -/

/-- The variables of the component. -/
abbrev Store (V : Type) := Nat → V

/-- A node of the content of an element in the template: text, an expression tag, an element with
    attributes, or a block. A block selects, for the current state, the branches that it renders,
    each with a key: an `if` block one of its branches, a `key` block its content with the value of
    its expression as key, an `each` block its body once for each item (sec-bindcontent,
    bind.content.children-static). -/
inductive TNode (V : Type) where
  | text (s : String)
  | expr (f : Store V → V)
  | el (tag : String) (attrs : List (String × (Store V → V))) (kids : List (TNode V))
  | block (sel : Store V → List (V × Nat)) (branches : List (List (TNode V)))

mutual
/-- An instance of a template node. An expression tag has its Text node: `shown` is its data, and
    `born` the state in which it was created; an attribute has the value it was set to; a block has
    the branches that it has rendered, with their keys. -/
inductive Inst (V : Type) where
  | text (s : String)
  | expr (f : Store V → V) (born : Store V) (shown : String)
  | el (tag : String) (attrs : List (String × (Store V → V) × Option String)) (kids : Insts V)
  | block (sel : Store V → List (V × Nat)) (branches : List (List (TNode V))) (cur : Branches V)
/-- The instances of the nodes of a fragment. -/
inductive Insts (V : Type) where
  | nil
  | cons (i : Inst V) (is : Insts V)
/-- The branches that a block has rendered: key, index of the branch, instance. -/
inductive Branches (V : Type) where
  | nil
  | cons (key : V) (idx : Nat) (kids : Insts V) (rest : Branches V)
end

/-- The text of an expression tag: nothing for undefined and null, `v + ""` otherwise. -/
def exprText (J : JsOps V) (v : V) : String := if J.nullish v then "" else (textOf J .default v).getD ""

/-- The value of an attribute: none for undefined and null, its String otherwise. -/
def attrText (J : JsOps V) (v : V) : Option String :=
  if J.nullish v then none else some ((textOf J .string v).getD "")

/-- The attributes of an element in the state `σ`. -/
def mkAttrs (J : JsOps V) (σ : Store V) (as : List (String × (Store V → V))) :
    List (String × (Store V → V) × Option String) := as.map (fun a => (a.1, a.2, attrText J (a.2 σ)))

/-- The branches with the keys and indices of `ks`: an instance that `find` has for the key and the
    index, or the one of `fresh` (sec-bindcontent). -/
def mkBranches (find : V → Nat → Option (Insts V)) (fresh : List (Insts V)) :
    List (V × Nat) → Branches V
  | [] => .nil
  | (k, i) :: ks =>
    .cons k i ((find k i).getD (fresh.getD i .nil)) (mkBranches find fresh ks)

mutual
/-- Creates an instance of a node in the state `σ` (sec-instantiatefragment): the expression tags
    and the attributes are evaluated in `σ`, and the blocks render the branches they select. -/
def create (J : JsOps V) (σ : Store V) : TNode V → Inst V
  | .text s => .text s
  | .expr f => .expr f σ (exprText J (f σ))
  | .el tag as kids => .el tag (mkAttrs J σ as) (creates J σ kids)
  | .block sel brs => .block sel brs (mkBranches (fun _ _ => none) (createBranches J σ brs) (sel σ))
/-- Creates the instances of the nodes of a fragment. -/
def creates (J : JsOps V) (σ : Store V) : List (TNode V) → Insts V
  | [] => .nil
  | t :: ts => .cons (create J σ t) (creates J σ ts)
/-- An instance of each branch of a block. -/
def createBranches (J : JsOps V) (σ : Store V) : List (List (TNode V)) → List (Insts V)
  | [] => []
  | b :: bs => creates J σ b :: createBranches J σ bs
end

/-- The first rendered branch with the key `k` and the index `i`. -/
def Branches.find [DecidableEq V] (k : V) (i : Nat) : Branches V → Option (Insts V)
  | .nil => none
  | .cons k' i' b rest => if k' = k ∧ i' = i then some b else rest.find k i

mutual
/-- Updates an instance to the state `σ`: attributes get their current values, a
    block keeps the branches whose key it selects again and creates the others, and the text of an
    expression tag is updated, unless `frozen` holds (bind.content.children-static). -/
def Inst.update [DecidableEq V] (J : JsOps V) (frozen : Bool) (σ : Store V) : Inst V → Inst V
  | .text s => .text s
  | .expr f b s => if frozen then .expr f b s else .expr f b (exprText J (f σ))
  | .el tag as kids => .el tag (as.map (fun a => (a.1, a.2.1, attrText J (a.2.1 σ)))) (kids.update J frozen σ)
  | .block sel brs cur =>
    .block sel brs (mkBranches (fun k i => (cur.update J frozen σ).find k i) (createBranches J σ brs) (sel σ))
/-- Updates the instances of a fragment. -/
def Insts.update [DecidableEq V] (J : JsOps V) (frozen : Bool) (σ : Store V) : Insts V → Insts V
  | .nil => .nil
  | .cons i is => .cons (i.update J frozen σ) (is.update J frozen σ)
/-- Updates the rendered branches of a block. -/
def Branches.update [DecidableEq V] (J : JsOps V) (frozen : Bool) (σ : Store V) : Branches V → Branches V
  | .nil => .nil
  | .cons k i b rest => .cons k i (b.update J frozen σ) (rest.update J frozen σ)
end

mutual
/-- The DOM nodes of an instance. -/
def Inst.dom : Inst V → List DNode
  | .text s => [.text s]
  | .expr _ _ s => [.text s]
  | .el tag as kids => [.el tag (as.filterMap (fun a => a.2.2.map (fun s => (a.1, s)))) kids.dom]
  | .block _ _ cur => cur.dom
/-- The DOM nodes of a fragment. -/
def Insts.dom : Insts V → List DNode
  | .nil => []
  | .cons i is => i.dom ++ is.dom
/-- The DOM nodes of the branches of a block. -/
def Branches.dom : Branches V → List DNode
  | .nil => []
  | .cons _ _ b rest => b.dom ++ rest.dom
end

/-- The content of an element: the instance of its template, or nodes that a content binding or the
    user put in its place (bind.content.set: they replace the children). Updates of the template
    then reach only detached nodes. -/
inductive Content (V : Type) where
  | tmpl (kids : Insts V)
  | dom (nodes : List DNode)

/-- The DOM nodes of a content. -/
def Content.nodes : Content V → List DNode
  | .tmpl k => k.dom
  | .dom d => d

/-- An update of the content to the state `σ`. -/
def Content.update [DecidableEq V] (J : JsOps V) (frozen : Bool) (σ : Store V) : Content V → Content V
  | .tmpl k => .tmpl (k.update J frozen σ)
  | .dom d => .dom d

/-! ## Elements -/

/-- An element with a binding: its type property (`textarea` for a `textarea`, the empty String for an
    element that has none), its content attributes, its content, and its state: the value and the
    checkedness, none while the dirty flag of HTML is false (they then follow the attributes or the
    children), its FileList, the parts of a date that the user has typed while it is incomplete
    (`entry`), and the Strings that its `value` or content property has been set to, in order. -/
structure El (V : Type) where
  type : String
  attrs : List (String × String)
  content : Content V
  value : Option String
  checked : Option Bool
  files : Option V
  entry : String
  writes : List String

/-- The value of a content attribute. -/
def El.attr (e : El V) (n : String) : Option String := (e.attrs.find? (·.1 == n)).map (·.2)

/-- Sets a content attribute (DOM setAttribute). -/
def setAttr (n s : String) (as : List (String × String)) : List (String × String) :=
  if as.any (·.1 == n) then as.map (fun a => if a.1 == n then (n, s) else a) else as ++ [(n, s)]

/-- Removes a content attribute (DOM removeAttribute). -/
def removeAttr (n : String) (as : List (String × String)) : List (String × String) :=
  as.filter (fun a => !(a.1 == n))

/-- The types whose `value` property is not a state of its own but reflects the `value` attribute (HTML,
    the modes default and default/on of the `value` attribute; `file` is not modelled). -/
def reflectingTypes : List String := ["checkbox", "radio", "hidden", "submit", "image", "reset", "button"]

/-- Whether the `value` property is a state of its own (HTML, the mode value; a `textarea`). -/
def El.ownValue (e : El V) : Bool := !reflectingTypes.contains e.type

/-- The `defaultValue` property: the text children of a `textarea`, the `value` attribute of an input
    (HTML; bind.value.textarea, bind.hydrate.user-input). -/
def El.dflt (e : El V) : String :=
  if e.type == "textarea" then textContents e.content.nodes else (e.attr "value").getD ""

/-- The `value` property (HTML): the value that was set or typed, or the sanitized default while there is
    none; for a type that reflects the attribute, the attribute, or `on` for a checkbox or a radio
    button without one. -/
def El.val (H : Host V) (e : El V) : String :=
  if e.ownValue then e.value.getD (H.san e.type e.dflt)
  else (e.attr "value").getD (if e.type == "checkbox" || e.type == "radio" then "on" else "")

/-- The setter of the `value` property (HTML): it sets the sanitized value, and what the user typed of an
    incomplete date is lost; for a type that reflects the attribute, it sets the attribute. -/
def El.setVal (H : Host V) (s : String) (e : El V) : El V :=
  if e.ownValue then { e with value := some (H.san e.type s), entry := "", writes := e.writes ++ [s] }
  else { e with attrs := setAttr "value" s e.attrs, writes := e.writes ++ [s] }

/-- The `defaultChecked` property. -/
def El.dfltChecked (e : El V) : Bool := (e.attr "checked").isSome

/-- The `checked` property. -/
def El.checkedness (e : El V) : Bool := e.checked.getD e.dfltChecked

/-- Whether an input is number-like (sec-bind-value). -/
def El.numLike (e : El V) : Bool := e.type == "number" || e.type == "range"

/-- The conversion of the value of an input for an assignment (sec-bindvalue steps 2.b and 4.a,
    bind.value.input-event, bind.value.number). -/
def El.conv (J : JsOps V) (e : El V) (s : String) : V := if e.numLike then toBound J s else J.str s

/-! ## The steps of bind:value, bind:files and the content bindings -/

/-- The errors that a run can throw: the runtime error of bind.value.checkbox, the TypeError of
    ToPrimitive and ToString, and the depth limit of a flush (sec-flush). -/
inductive Err where
  | checkbox
  | typeError
  | depth
  deriving DecidableEq, Repr

/-- The code of the runtime error (bind.value.checkbox). -/
def Err.code : Err → String
  | .checkbox => "bind_invalid_checkbox_value"
  | .typeError => "TypeError"
  | .depth => "effect_update_depth_exceeded"

/-- The String that the binding writes for the bound value `v`: the empty String for undefined and null
    (sec-bindvalue steps 1.b and 5.e). -/
def outText (J : JsOps V) (v : V) : Option String := if J.nullish v then some "" else textOf J .string v

/-- The binding effect of `bind:value` (sec-bindvalue step 5) for the bound value `v`: the element after it,
    or the error it throws (bind.value.checkbox, bind.value.number-same, bind.value.date-partial,
    bind.value.property). -/
def valueEffect (J : JsOps V) (H : Host V) (dev : Bool) (v : V) (e : El V) : Except Err (El V) :=
  if dev && e.type == "checkbox" then .error .checkbox
  else if e.numLike && J.strictEq v (toBound J (e.val H)) then .ok e
  else if e.type == "date" && !J.toBool v && e.val H == "" then .ok e
  else if J.strictEq v (J.str (e.val H)) then .ok e
  else match outText J v with
    | some s => .ok (e.setVal H s)
    | none => .error .typeError

/-- What the setup of `bind:value` assigns (sec-bindvalue step 4, bind.value.default-value,
    bind.hydrate.user-input). -/
def valueSetup (J : JsOps V) (H : Host V) (hydrating : Bool) (v : V) (e : El V) : Option V :=
  if (hydrating && e.dflt != e.val H) || (J.nullish v && e.val H != "") then some (e.conv J (e.val H)) else none

/-- What the setup of `bind:checked` assigns (sec-bindchecked step 3). -/
def checkedSetup (J : JsOps V) (hydrating : Bool) (v : V) (e : El V) : Option V :=
  if (hydrating && e.dfltChecked != e.checkedness) || J.nullish v then some (J.bool e.checkedness) else none

/-- The binding effect of `bind:files` (sec-bindfiles step 4): the setter ignores a value that is not a
    FileList. -/
def filesEffect (H : Host V) (v : V) (e : El V) : El V := if H.isFileList v then { e with files := some v } else e

/-- The binding effect of a content binding (sec-bindcontent step 2, bind.content.set,
    bind.content.nullish): the element after it and the value it assigns, or the error it throws. -/
def contentEffect (J : JsOps V) (H : Host V) (q : CProp) (v : V) (e : El V) : Except Err (El V × Option V) :=
  if J.strictEq (J.str (getProp H q e.content.nodes)) v then .ok (e, none)
  else if J.nullish v then .ok (e, some (J.str (getProp H q e.content.nodes)))
  else match textOf J .default v with
    | some s => .ok ({ e with content := .dom (setProp H q s), writes := e.writes ++ [s] }, none)
    | none => .error .typeError

/-! ## Laws -/

/-- The facts of ECMA-262 about the operations that the proofs use (hypotheses, not axioms): those of
    `BLaws`; two strictly equal values have the same ToBoolean, nullishness, strict equalities and
    Strings; and ToNumber never gives undefined or null. The executable's values satisfy them
    (`Cmd.jsLaws`). -/
structure JLaws (J : JsOps V) : Prop where
  base : BLaws J.toB
  textOf_str : ∀ h s, textOf J h (J.str s) = some s
  cong_nullish : ∀ a b, J.strictEq a b = true → J.nullish a = J.nullish b
  cong_toBool : ∀ a b, J.strictEq a b = true → J.toBool a = J.toBool b
  cong_eq : ∀ a b c, J.strictEq a b = true → J.strictEq a c = J.strictEq b c
  cong_text : ∀ a b h, J.strictEq a b = true → textOf J h a = textOf J h b
  toNumber_nullish : ∀ s, J.nullish (J.toNumber s) = false
  null_nullish : J.nullish J.null = true

/-- The facts of HTML that the proofs use: sanitization is idempotent, and the value of a number-like input
    is the empty String or a valid floating-point number, whose ToNumber is not NaN. -/
structure HLaws (J : JsOps V) (H : Host V) : Prop where
  san_idem : ∀ t s, H.san t (H.san t s) = H.san t s
  num_self : ∀ t s, (t = "number" ∨ t = "range") →
    J.strictEq (toBound J (H.san t s)) (toBound J (H.san t s)) = true

end SvelteRender.Pkg11Bindings05
