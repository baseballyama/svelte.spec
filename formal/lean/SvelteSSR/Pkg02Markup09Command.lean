/-
  Annex D.7 (SvelteSSR), work package 02-markup-09: the command `render-attributes` of `svelte-model`, from which
  `tools/lean-packages/02-markup-09.js` makes tests.

  It creates the regular elements of a fragment with `create`, runs `update` for each further step, and prints
  the attributes and the properties of every element, in tree order. Input:

    { "fragment": <Fragment>, "steps": [[["v", "1"]], [["v", "2"]]], "edits": [[[0, "value", "u"]], …],
      "active": false }

  The value of a name is an expression of the tiny language or `() => n`. `edits[i]` are done after step `i`:
  `[k, "value", text]`, `[k, "checked", bool]`, `[k, "attr", name, text or null]` on the element `k`. `active`
  says that another element has the focus before. Output:

    { "server": [E], "steps": [{ "elements": [E], "active": k | "outside" | null }] }

  where E is `{"attrs": [[xlink, name, text]], "form": {"value", "defaultValue", "checked", "defaultChecked"},
  "props": [[name, [type, text]]]}`; the output of the server is for the scope of the first step, without the
  value of a `textarea`; it is null for a start tag with a `special` attribute. An element with a spread
  attribute is accepted only as `<progress {...e}>` where `e` is an object with the key `value` only
  (`spreadStep`, sec-applyspreadattributes).
-/
import SvelteSSR.Pkg02Markup09
import SvelteSSR.Pkg19CustomElements08Command
import SvelteRender.Pkg02Markup09Form
import SvelteRender.Pkg02Markup09Html
import SvelteRender.Command

namespace SvelteSSR.Pkg02Markup09.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Pkg02Markup09

/-- An element of the fragment. -/
structure El where
  T : Tag
  items : List Pkg02Markup09.Item
  spread : Option Js
  text : String

/-- The types of `input` whose value sanitization `htmlIdl` describes. -/
def types : List String := ["text", "search", "tel", "password", "url", "email", "number", "hidden", "submit", "reset",
  "button", "checkbox", "radio", "textarea"]

/-- One element: its attributes, which must be of the model. -/
def elOf (ns : Ns) (e : Element) : Except String El := do
  let items := itemsOf e.attributes
  let spreads := e.attributes.filterMap fun a => match a with
    | .spread e _ => some e
    | _ => none
  if items.length + spreads.length ≠ e.attributes.length then throw "an attribute or a spread attribute is expected"
  let text ← if e.name ≠ "textarea" then pure "" else String.join <$> e.children.mapM fun c => match c with
    | .text t => pure t.data
    | _ => throw "the content of a textarea is a text"
  let T := Tag.of ns e.name (e.name = "textarea" && !e.children.isEmpty) items
  if T.custom then throw "custom elements are outside the model"
  if ns == .html && e.name == "input" && !types.contains T.type then throw s!"the type {T.type}"
  if e.name = "input" && items.any (fun i => i.1.toLower == "type" && !isStatic i.2) then throw "a type that is an expression"
  if items.any fun i => (route T i matches .other) || (route T i matches .select && !isStatic i.2) then
    throw "class, style and the selection of a select are outside the model"
  match spreads with
  | [] => pure ⟨T, items, none, text⟩
  | [s] =>
    if e.name = "progress" && items.isEmpty then pure ⟨T, [], some s, text⟩
    else throw "a spread attribute is accepted only alone on a progress element"
  | _ => throw "more than one spread attribute"

mutual
/-- The regular elements of a node, in tree order. -/
partial def elsOf (ns : Ns) : Node → Except String (List El)
  | .text _ | .expressionTag _ | .comment _ => pure []
  | .element e => do
    if e.form != .regular then throw "a regular element is expected"
    let ns := Lower.elementNs ns e.name
    pure ((← elOf ns e) :: (← elsOfL (Lower.childNs ns e.name) e.children))
  | _ => throw "a block, a component or a tag is outside the model"
/-- The regular elements of a fragment. -/
partial def elsOfL (ns : Ns) (l : List Node) : Except String (List El) := do
  pure (← l.mapM (elsOf ns)).flatten
end

/-- The value of a name: an expression of the tiny language, or the function `() => n`. -/
def scopeOf (st : List (String × String)) : Except String (Scope TV) :=
  st.mapM fun (n, e) => match e.dropPrefix? "() => " with
    | some r => match r.toNat? with
      | some k => pure (n, Bind.val (.host k))
      | none => throw s!"the function {e}"
    | none => do
      match ← Cmd.stepScope [(n, e)] with
      | [b] => pure b
      | _ => throw "one value"

/-- A result. -/
def lift {α : Type} : R TV α → Except String α
  | .ok a => pure a
  | .error (.js v) => throw s!"throws {Tiny.toStr v}"
  | .error (.model m) => throw m

/-- The operations of ApplySpreadAttributes on the values of the command. -/
def so : Unify.Spread.SO TV where
  sameValue := strictEq
  nullish := tiny.nullish
  isUndef v := strictEq v .undef
  isFn v := match v with
    | .host _ => true
    | _ => false
  isStr v := match v with
    | .str _ => true
    | _ => false
  truthy := toBoolean
  null := .null
  undef := .undef
  empty := .str ""
  false_ := .bool false
  classValue v := v

/-- A state of an element: `Live`, and the previous object of a spread attribute. -/
structure St where
  L : Live TV
  prev : BindEventsExt.Markup.Obj TV := []

/-- Step 6 of ApplySpreadAttributes for the key `value` of a `progress` element (`spread_progress`). -/
def spreadStep (E : El) (sc : Scope TV) (e : Js) (s : St) : Except String St := do
  let kvs ← match ← lift (tiny.eval sc e) with
    | .obj kvs => pure kvs
    | _ => throw "the spread object"
  let w ← match kvs with
    | [("value", w)] => pure w
    | _ => throw "the spread object has the key value only"
  let K : Unify.Spread.EK := ⟨false, false, false, hasSetter htmlIdl E.T, id⟩
  let mut d := s.L.dom
  for a in Unify.Spread.step6 so K .init s.prev "value" w do
    match a with
    | .setProp p v => d ← lift (setProp tiny htmlIdl E.T p v d)
    | _ => throw "an operation of the spread attribute"
  pure ⟨{ s.L with dom := d }, kvs⟩

/-- One step of an element: its creation or an update. -/
def stepEl (E : El) (sc : Scope TV) : Option St → Except String St
  | none => do
    let L ← lift (create tiny htmlIdl E.T E.items E.text sc)
    match E.spread with
    | none => pure ⟨L, []⟩
    | some e => spreadStep E sc e ⟨L, []⟩
  | some s => match E.spread with
    | none => do pure ⟨← lift (update tiny htmlIdl E.T E.items sc s.L), []⟩
    | some e => spreadStep E sc e s

/-- Whether an element is focusable: a control that is not disabled, a link, or an element with `tabindex`. -/
def focusable (E : El) (d : Dom TV) : Bool :=
  let has := fun n => (look d.attrs (false, n)).isSome
  has "tabindex" || (E.T.name == "a" && has "href") ||
    (["input", "textarea", "select", "button"].contains E.T.name && !has "disabled" && E.T.type != "hidden")

/-- Attributes in the output, sorted by name. -/
def attrsJson (l : List (Key × String)) : Json :=
  .arr ((l.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)).map fun a =>
    Json.arr #[.bool a.1.1, .str a.1.2, .str a.2]).toArray

/-- What reading a property gives after the assignment of a value, which `Dom.props` has: `muted` and
    `indeterminate` are Booleans (Web IDL converts the assigned value with ToBoolean). -/
def readProp (T : Tag) (n : String) (v : TV) : TV :=
  if ["muted", "indeterminate"].contains n && htmlIdl.kind T.ns T.name n == PKind.own then .bool (toBoolean v) else v

/-- The state of an element. -/
def elJson (E : El) (d : Dom TV) : Json :=
  let form := if ["input", "textarea"].contains E.T.name then
      [("value", Json.str (if E.T.own htmlIdl then d.valueOf htmlIdl E.T
          else if ["checkbox", "radio"].contains E.T.type then (look d.attrs (false, "value")).getD "on"
          else (look d.attrs (false, "value")).getD "")),
        ("defaultValue", Json.str (d.defaultOf E.T))] ++
        (if E.T.name == "input" then [("checked", Json.bool d.checkedOf), ("defaultChecked", .bool d.defaultCheckedOf)] else [])
    else []
  Json.mkObj [("attrs", attrsJson d.attrs), ("form", Json.mkObj form),
    ("props", toJson (d.props.map fun (n, v) => (n, match readProp E.T n v with
      | .host k => ("function", toString k)
      | .bool b => ("boolean", toString b)
      | .num k => ("number", toString k)
      | .str s => ("string", s)
      | v => ("other", tinyStr v))))]

/-- The attributes of the server; null for a start tag that `serverAttrs` does not model (`special`). -/
def serverJson (E : El) (sc : Scope TV) : Except String Json := do
  if E.items.any (special E.T.ns E.T.name) then return .null
  let S := Pkg19CustomElements08.Cmd.host
  let as ← lift (match E.spread with
    | some e => Pkg19CustomElements08.srvAttrs S E.T.ns E.T.name [.spread e] sc
    | none => serverAttrs S E.T.ns E.T.name E.items sc)
  pure (toJson (as.mergeSort fun a b => decide (a.1 ≤ b.1)))

/-- An edit of a step. -/
def editOf (j : Json) : Except String (Nat × Edit TV) := do
  match ← j.getArr? with
  | #[k, "value", .str s] => do pure (← k.getNat?, .value s)
  | #[k, "checked", .bool b] => do pure (← k.getNat?, .checked b)
  | #[k, "attr", .str n, .str s] => do pure (← k.getNat?, .attr (false, n) (some s))
  | #[k, "attr", .str n, .null] => do pure (← k.getNat?, .attr (false, n) none)
  | _ => throw s!"unknown edit {j.compress}"

/-- The input of `render-attributes`. -/
structure In where
  fragment : Fragment
  steps : List (List (String × String))
  edits : Option (List (List Json)) := none
  active : Option Bool := none
deriving FromJson

/-- `render-attributes` on one input. -/
def run1 (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String In)
  let els ← elsOfL .html inp.fragment
  let scopes ← inp.steps.mapM scopeOf
  let server ← match scopes with
    | sc :: _ => els.mapM (serverJson · sc)
    | [] => throw "a step is expected"
  let mut sts : List (Option St) := els.map fun _ => none
  let mut active : Option Nat := if inp.active.getD false then some els.length else none
  let mut out : Array Json := #[]
  for (sc, i) in scopes.zipIdx do
    let old := sts.map fun s => (s.map (·.L.dom.queued)).getD 0
    let new ← (els.zip sts).mapM fun (E, s) => stepEl E sc s
    let doms := new.map (·.L.dom)
    -- the microtasks of this step
    let asked := (doms.zip old).map fun (d, q) => { d with queued := d.queued - q }
    active := settle (fun k => match (els.zip doms)[k]? with
      | some (E, d) => focusable E d
      | none => true) active asked
    out := out.push (Json.mkObj [("elements", Json.arr ((els.zip doms).map fun (E, d) => elJson E d).toArray),
      ("active", match active with
        | none => .null
        | some k => if k < els.length then toJson k else "outside")])
    let edits ← (((inp.edits.getD [])[i]?).getD []).mapM editOf
    sts := new.zipIdx.map fun (s, k) => some { s with L := { s.L with
      dom := edits.foldl (fun d (k', x) => if k' = k then edit x d else d) s.L.dom } }
  pure (Json.mkObj [("server", Json.arr server.toArray), ("steps", Json.arr out)])

/-- The command (sec-annex-d-core-executable). An array of inputs is answered by an array. -/
def attributes : SvelteCore.Command where
  name := "render-attributes"
  summary := "attributes of regular elements with DOM properties: values, checkedness, defaults, focus, per step, and the server output (Annex D.7)"
  run
    | .arr items => pure (Json.arr (items.map fun i => match run1 i with
        | .ok o => o
        | .error e => Json.mkObj [("error", .str e)]))
    | j => run1 j

end SvelteSSR.Pkg02Markup09.Cmd
