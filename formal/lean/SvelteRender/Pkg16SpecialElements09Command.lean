/-
  Annex D.6 (SvelteRender): the subcommand `svelte-element` of `svelte-model` (sec-annex-d-core-executable):
  `run` and `srvL` of `SvelteRender/Pkg16SpecialElements09.lean` for a template with `<svelte:element>`s.

  Input (JSON): { "template": [<node>, ...], "scope": {name: <value>}, "steps": [<step>, ...], "intro"?: bool,
  "dev"?: bool, "customs"?: {tag: [name of a property, ...]}, "refs"?: [variable, ...], "server"?: bool }.
  * A <node> is ["text", [<part>, ...]], ["blank"], ["el", ns, tag, [<item>, ...], [<node>, ...]],
    ["dyn", ns, expression, [<item>, ...], [<node>, ...]], ["if", expression, [<node>, ...]] or
    ["bound", [<node>, ...], null | [parameter, [<node>, ...]]].
  * An <item> is ["attr", name, <attribute value>], ["class", <attribute value>], ["style", <attribute value>],
    ["classDir", name, expression], ["styleDir", name, <attribute value>], ["on", type, expression],
    ["use", expression, expression | null], ["attach", expression], ["bind", variable] or
    ["in", expression, global].
  * An <attribute value> is true (no value), a String (text), { "e": expression } or an array of <part>s; a
    <part> is a String or { "e": expression }. Expressions are texts of the tiny language.
  * A <value> is null, a Boolean, an integer, a String, an array, { "undefined": true } or { "fn": number }.
  * A <step> is ["update", {name: <value>}] (the names that change), ["assign", variable] or ["unmount"].

  Output: { "steps": [<page>, ...] }, after the mount and after each step: the acts since the step before,
  the values of the variables `refs`, the document fragment, and the exception that escaped. With "server":
  { "html": string, "warnings": [code, ...], "error": string | null }; the attributes are not in the output,
  so a template with items is rejected.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events03
import SvelteRender.Pkg16SpecialElements09
import SvelteRender.Pkg14ElementDirectives03Tiny

namespace SvelteRender.Pkg16SpecialElements09.Cmd

open Lean SvelteCore SvelteRender.Tiny

/-! ## The oracles of the subcommand -/

/-- ASCII white space, U+0000, `/` and `>` end or break a tag name (DOM, valid element local name). -/
def breaksName (c : Char) : Bool :=
  isAsciiWs c || c == '\x00' || c == '/' || c == '>'

/-- A valid element local name (DOM, valid element local name). -/
def validName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    if c.isAlpha then !cs.any breaksName
    else (c == ':' || c == '_' || c.toNat ≥ 0x80) &&
      cs.all fun d => d.isAlphanum || d == '-' || d == '.' || d == ':' || d == '_' || d.toNat ≥ 0x80

/-- The tag names that server rendering accepts (sec-svelte-element-server), for ASCII names: letters and
    digits after a letter, and after the first `-` also `-`, `.` and `_`. -/
def srvName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha &&
    (cs.dropWhile Char.isAlphanum).all fun d => d.isAlphanum || d == '-' || d == '.' || d == '_' &&
      (cs.dropWhile Char.isAlphanum).head? == some '-'

/-- An exception that the `failed` snippets of the tests print by its name. -/
def errOf (name : String) : TV := .obj [("name", .str name)]

/-- The HTML elements with a property `disabled` that the tests use (HTML standard, attr-fe-disabled). -/
def hasDisabled (ns : Ns) (tag : String) : Bool := ns == .html && ["button", "fieldset", "input"].contains tag

/-- The oracles: the tiny language, elements that have no property setter except `disabled` (`hasDisabled`) and
    those of the custom elements of the input, and names that are lowercased on HTML elements that are not custom elements. -/
def world (dev : Bool) (customs : List (String × List String)) : World TV where
  C := ctx
  O := Pkg14ElementDirectives03.tinyX.O
  facts ns tag :=
    let props := if ns == .html then customs.lookup tag else none
    { input := tag == "input", option := tag == "option", custom := props.isSome
      hasSetter := fun k => (props.getD []).contains k || (hasDisabled ns tag && k == "disabled")
      norm := if ns == .html && props.isNone then String.toLower else id }
  isProp := Pkg12Events03.propertyNames.contains
  valid := validName
  domErr _ := errOf "InvalidCharacterError"
  thisErr := errOf "svelte_element_invalid_this_value"
  srvValid := srvName
  srvErr _ := errOf "dynamic_element_invalid_tag"
  dev := dev

/-! ## Input -/

/-- An expression of the tiny language. -/
def js (s : String) : Js := ⟨.expression, ⟨0, 0⟩, s⟩

/-- A part of a text. -/
def partOf : Json → Except String TPart
  | .str s => .ok (.text s)
  | j => do .ok (.expr (js (← j.getObjValAs? String "e")))

/-- The value of an attribute. -/
def avalOf : Json → Except String AVal
  | .bool _ => .ok .bool
  | .str s => .ok (.text s)
  | .arr ps => .concat <$> ps.toList.mapM partOf
  | j => do .ok (.expr (js (← j.getObjValAs? String "e")))

/-- An item of a start tag. -/
def itemOf (j : Json) : Except String Item := do
  match (← j.getArr?).toList with
  | [.str "attr", .str k, v] => return .tag (.attr k (← avalOf v))
  | [.str "class", v] => return .tag (.classAttr (← avalOf v) true)
  | [.str "style", v] => return .tag (.styleAttr (← avalOf v))
  | [.str "classDir", .str n, .str e] => return .tag (.classDir n (js e))
  | [.str "styleDir", .str n, v] => return .tag (.styleDir n (← avalOf v) false)
  | [.str "on", .str t, .str e] => return .tag (.event t (js e))
  | [.str "use", .str f, .null] => return .use (js f) none
  | [.str "use", .str f, .str a] => return .use (js f) (some (js a))
  | [.str "attach", .str e] => return .attach (js e)
  | [.str "bind", .str x] => return .bindThis x
  | [.str "in", .str f, .bool g] => return .intro (js f) g
  | _ => throw s!"item {j.compress}"

/-- A namespace. -/
def nsOf : String → Except String Ns
  | "html" => .ok .html
  | "svg" => .ok .svg
  | "mathml" => .ok .mathml
  | s => .error s!"namespace {s}"

/-- A node; the first argument bounds the nesting. -/
def nodeOf : Nat → Json → Except String Node
  | 0, _ => .error "nesting"
  | n + 1, j => do
    match (← j.getArr?).toList with
    | [.str "text", .arr ps] => return .text (← ps.toList.mapM partOf)
    | [.str "blank"] => return .blank
    | [.str "el", .str ns, .str t, .arr is, .arr ks] =>
      return .el (← nsOf ns) t (← is.toList.mapM itemOf) (← ks.toList.mapM (nodeOf n))
    | [.str "dyn", .str ns, .str e, .arr is, .arr ks] =>
      return .dyn (← nsOf ns) (js e) (← is.toList.mapM itemOf) (← ks.toList.mapM (nodeOf n))
    | [.str "if", .str e, .arr ks] => return .ifb (js e) (← ks.toList.mapM (nodeOf n))
    | [.str "bound", .arr ks, .null] => return .bound (← ks.toList.mapM (nodeOf n)) none
    | [.str "bound", .arr ks, .arr #[.str x, .arr fs]] =>
      return .bound (← ks.toList.mapM (nodeOf n)) (some (x, ← fs.toList.mapM (nodeOf n)))
    | _ => throw s!"node {j.compress}"

/-- A value; the first argument bounds the nesting. -/
def valueOf : Nat → Json → Except String TV
  | 0, _ => .error "nesting"
  | _, .null => .ok .null
  | _, .bool b => .ok (.bool b)
  | _, .str s => .ok (.str s)
  | n + 1, .arr xs => .arr <$> xs.toList.mapM (valueOf n)
  | _, j => match j.getObjValAs? Nat "fn", j.getInt? with
    | .ok k, _ => .ok (.host k)
    | _, .ok i => .ok (.num i)
    | _, _ => match j.getObjVal? "undefined" with
      | .ok _ => .ok .undef
      | .error _ => .error s!"value {j.compress}"

/-- The bindings of an object. -/
def scopeOf (j : Json) : Except String (Scope TV) := do
  (← j.getObj?).toList.mapM fun (k, v) => do return (k, .val (← valueOf 8 v))

/-- The operations, each with the scope after it: an update changes the scope before it. -/
def opsOf : Scope TV → List Json → Except String (List (Op TV))
  | _, [] => .ok []
  | sc, j :: js => do
    match (← j.getArr?).toList with
    | [.str "update", o] => do
      let new ← scopeOf o
      let sc := new ++ sc.filter fun p => !new.any (·.1 == p.1)
      return .update sc :: (← opsOf sc js)
    | [.str "assign", .str x] => return .assign x :: (← opsOf sc js)
    | [.str "unmount"] => return .unmount :: (← opsOf sc js)
    | _ => throw s!"step {j.compress}"

/-! ## Output -/

/-- A value: the number of a function, or its String. -/
def valJson : TV → Json
  | .host n => Json.mkObj [("fn", n)]
  | v => toStr v

/-- An act. -/
def actJson : Act TV → Json
  | .warn c => toJson ["warn", c]
  | .destroy i f => .arr #["destroy", i, valJson f]
  | .detach i f => .arr #["detach", i, valJson f]
  | .unbind i x => .arr #["unbind", i, x]
  | .update i f a => .arr #["update", i, valJson f, valJson a]
  | .use i f a => .arr ((#["use", i, valJson f] : Array Json) ++ (a.map valJson).toArray)
  | .attach i f => .arr #["attach", i, valJson f]
  | .bind i x => .arr #["bind", i, x]
  | .intro i f => .arr #["intro", i, valJson f]

/-- The value of a variable. -/
def refJson : Ref → Json
  | .undef => "undefined"
  | .null => .null
  | .node i => i
  | .other => "other"

/-- An element without its content. The property `disabled` is reflected: the content attribute is the empty String
    when the property is truthy, and absent otherwise (HTML standard, reflecting content attributes); the templates
    of the tests do not give it Strings. The names of its attributes and properties are among the names in its
    start tag, normalized. -/
def elemJson (W : World TV) (e : Elem TV) (kids : List Json) : Json :=
  let E := W.facts e.ns e.tag
  let names := ((e.prev.map fun p => E.norm p.1) ++ e.prev.map (·.1)).eraseDups
  let pick (f : String → Option TV) := names.filterMap fun k => (f k).map fun v => toJson [k, toStr v]
  let reflected := hasDisabled e.ns e.tag
  let disabled := reflected && (e.els.props "disabled").any ctx.truthy
  let own (l : List Json) := if reflected then l.filter fun p => (p.getArrVal? 0).toOption != some (.str "disabled") else l
  Json.mkObj [("tag", e.tag), ("id", e.id),
    ("ns", match e.ns with | .html => "html" | .svg => "svg" | .mathml => "mathml"),
    ("attrs", toJson (pick e.els.attrs ++ if disabled then [toJson ["disabled", ""]] else [])),
    ("props", toJson (own (pick e.els.props))),
    ("classes", toJson e.data.classes),
    ("style", toJson (e.data.style.map fun ds => ds.map fun (n, v, _) => [n, v])),
    ("listeners", .arr (e.data.listeners.map fun (t, f) => Json.arr #[t, valJson f]).toArray),
    ("kids", .arr kids.toArray)]

mutual
/-- The nodes of the document that an instance has. -/
def domN (W : World TV) : Inst TV → List Json
  | .text s => [.str s]
  | .none | .off => []
  | .el e ks | .on _ e ks => [elemJson W e (domL W ks)]
  | .ifb _ ks | .bound _ ks => domL W ks
/-- The nodes of the document of a fragment. -/
def domL (W : World TV) : List (Inst TV) → List Json
  | [] => []
  | i :: is => domN W i ++ domL W is
end

/-- The name of an exception. -/
def errName : Err TV → String
  | .js v => match getProp v "name" with
    | .ok (.str s) => s
    | _ => toStr v
  | .model s => s!"model: {s}"

/-- The input. -/
structure Input where
  template : List Node
  scope : Scope TV
  steps : List (Op TV)
  intro : Bool
  world : World TV
  refs : List String
  server : Bool

/-- The input from its JSON form. -/
def inputOf (j : Json) : Except String Input := do
  let flag (k : String) (d : Bool) := (j.getObjValAs? Bool k).toOption.getD d
  let customs ← match j.getObjVal? "customs" with
    | .ok o => (← o.getObj?).toList.mapM fun (k, v) => do
      let ps : List String ← fromJson? v
      pure (k, ps)
    | .error _ => pure []
  let sc ← scopeOf (← j.getObjVal? "scope")
  let steps := (j.getObjValAs? (List Json) "steps").toOption.getD []
  return {
    template := ← (← j.getObjValAs? (List Json) "template").mapM (nodeOf 32)
    scope := sc
    steps := ← opsOf sc steps
    intro := flag "intro" true
    world := world (flag "dev" false) customs
    refs := (j.getObjValAs? (List String) "refs").toOption.getD []
    server := flag "server" false }

mutual
/-- Whether a start tag of a node has items. -/
def tagged : Node → Bool
  | .el _ _ is ks | .dyn _ _ is ks => !is.isEmpty || taggedL ks
  | .ifb _ ks => taggedL ks
  | .bound .. => true
  | _ => false
/-- Whether a start tag of a fragment has items. -/
def taggedL : List Node → Bool
  | [] => false
  | n :: ns => tagged n || taggedL ns
end

/-- A page after a step; `seen` is the number of acts before the step. -/
def pageJson (i : Input) (seen : Nat) (p : Page TV) : Json :=
  Json.mkObj [("acts", .arr ((p.log.drop seen).map actJson).toArray),
    ("refs", Json.mkObj (i.refs.map fun x => (x, refJson (p.refs x)))),
    ("dom", .arr (domL i.world (p.inst.getD [])).toArray),
    ("error", match p.err with | some e => errName e | none => .null)]

/-- The output of `svelte-element` for one input: the pages of `run` for every prefix of the steps, or the
    result of `srvL`. -/
def exec (j : Json) : Except String Json := do
  let i ← inputOf j
  if i.server then
    if taggedL i.template then throw "server rendering of attributes, directives or boundaries"
    let r := srvL i.world i.scope i.template 0
    let warns := r.acts.filterMap fun | .warn c => some c | _ => none
    let (html, err) := match r.val with
      | .ok s => (toJson s, .null)
      | .error e => (.null, toJson (errName e))
    return Json.mkObj [("html", html), ("warnings", toJson warns), ("error", err)]
  let pages := (List.range (i.steps.length + 1)).map fun k =>
    Pkg16SpecialElements09.run i.world i.template i.intro i.scope (i.steps.take k)
  let seen := 0 :: pages.map fun p => p.log.length
  return Json.mkObj [("steps", .arr ((seen.zip pages).map fun (n, p) => pageJson i n p).toArray)]

/-- The subcommand `svelte-element`. -/
def command : SvelteCore.Command where
  name := "svelte-element"
  summary := "<svelte:element> on the client (creation, changes of the tag, directives, bind:this, intros, " ++
    "exceptions) and the checks of development mode on the client and the server (input: {template, scope, steps, ...})"
  run j := match j with
    | .arr xs => do return .arr (← xs.mapM exec)
    | _ => exec j

end SvelteRender.Pkg16SpecialElements09.Cmd
