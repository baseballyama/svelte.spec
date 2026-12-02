/-
  Annex D.7 (SvelteSSR): the commands `ssr` and `hydrate` of `svelte-model`
  (sec-annex-d-ssr-executable).

  The executable cannot evaluate JavaScript. Its oracle (`tableOracle`) is an instance of
  `SsrOracle` built from data: a JSON value domain (`JVal`), a scope that maps names to values,
  and a table that gives, for the text of each expression fragment, a term of a small language
  (literals, variables, property reads) that the generator of the tests computes. The theorems
  never use this instance; they hold for every oracle.
-/
import SvelteSSR.Theorems

namespace SvelteSSR

open SvelteCore
open Lean (Json)

/-! ## Values -/

/-- The values of the table oracle: undefined, null, Booleans, integers, strings, arrays,
    objects and functions (identified by a number) (sec-annex-d-ssr-executable). -/
inductive JVal where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (fields : List (String × JVal))
  | fn (id : Nat)
deriving Inhabited

/-- A JSON value as a `JVal` (`{"$undefined":true}` is undefined, `{"$fn":n}` a function);
    `fuel` bounds the depth (sec-annex-d-ssr-executable). -/
def JVal.ofJson : Nat → Json → Except String JVal
  | 0, _ => .error "value too deep"
  | _ + 1, .null => .ok .null
  | _ + 1, .bool b => .ok (.bool b)
  | _ + 1, .num n =>
    if n.exponent = 0 then .ok (.num n.mantissa) else .error "only integers are supported"
  | _ + 1, .str s => .ok (.str s)
  | k + 1, .arr xs => (xs.toList.mapM (JVal.ofJson k)).map .arr
  | k + 1, .obj kvs =>
    let fields : List (String × Json) := kvs.toArray.toList
    match fields.lookup "$undefined", fields.lookup "$fn" with
    | some _, _ => .ok .undef
    | _, some (.num n) => .ok (.fn n.mantissa.toNat)
    | _, _ => (fields.mapM (fun (p : String × Json) => (JVal.ofJson k p.2).map (fun x => (p.1, x)))).map .obj

mutual
/-- The JSON form of a value (for the exceptions that a command reports) (sec-annex-d-ssr-executable). -/
def JVal.toJson : JVal → Json
  | .undef => Json.mkObj [("$undefined", true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (Lean.JsonNumber.fromInt n)
  | .str s => .str s
  | .arr xs => .arr (JVal.listToJson xs).toArray
  | .obj fs => Json.mkObj (JVal.fieldsToJson fs)
  | .fn i => Json.mkObj [("$fn", .num (Lean.JsonNumber.fromNat i))]
/-- The JSON form of a list of values (sec-annex-d-ssr-executable). -/
def JVal.listToJson : List JVal → List Json
  | [] => []
  | x :: xs => x.toJson :: JVal.listToJson xs
/-- The JSON form of the fields of an object (sec-annex-d-ssr-executable). -/
def JVal.fieldsToJson : List (String × JVal) → List (String × Json)
  | [] => []
  | (k, v) :: fs => (k, v.toJson) :: JVal.fieldsToJson fs
end

/-- Is the value undefined or null (sec-stringifytextvalue, each.collection.nullish). -/
def JVal.isNullish : JVal → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- ToBoolean ([ECMA-262, ToBoolean](https://tc39.es/ecma262/#sec-toboolean)), the truthiness
    of sec-if-block-runtime and attr.runtime.boolean. -/
def JVal.truthy : JVal → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => !s.isEmpty
  | _ => true

mutual
/-- ToString ([ECMA-262, ToString](https://tc39.es/ecma262/#sec-tostring); for arrays, `join`
    with `,`), used by StringifyTextValue (sec-stringifytextvalue) and attribute values
    (attr.runtime.stringified). Functions, whose ToString is their source text, are written
    `function`; the generated tests never stringify one. -/
def JVal.toStr : JVal → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => s
  | .arr xs => ",".intercalate (JVal.joinParts xs)
  | .obj _ => "[object Object]"
  | .fn _ => "function"
/-- The parts of `Array.prototype.join`: undefined and null are empty (sec-annex-d-ssr-executable). -/
def JVal.joinParts : List JVal → List String
  | [] => []
  | x :: xs => (if x.isNullish then "" else x.toStr) :: JVal.joinParts xs
end

/-! ## Terms -/

/-- A term of the table oracle: a literal, a variable of the scope, or a property read (sec-annex-d-ssr-executable). -/
inductive Term where
  | lit (v : JVal)
  | var (name : String)
  | member (obj : Term) (key : String)
deriving Inhabited

/-- A term from its JSON form `{"lit":v}`, `{"var":"x"}` or `{"member":[t,"k"]}` (sec-annex-d-ssr-executable). -/
def Term.ofJson : Nat → Json → Except String Term
  | 0, _ => .error "term too deep"
  | k + 1, j =>
    match j.getObjVal? "lit", j.getObjVal? "var", j.getObjVal? "member" with
    | .ok v, _, _ => (JVal.ofJson 64 v).map .lit
    | _, .ok (.str x), _ => .ok (.var x)
    | _, _, .ok (.arr #[t, .str key]) => (Term.ofJson k t).map (fun t' => .member t' key)
    | _, _, _ => .error s!"invalid term {j.compress}"

/-- The value of a term in a scope (GetValue of a reference, GetV of a property) (sec-annex-d-ssr-executable). -/
def Term.eval (σ : List (String × JVal)) : Term → Except JVal JVal
  | .lit v => .ok v
  | .var x =>
    match σ.lookup x with
    | some v => .ok v
    | none => .error (.str s!"ReferenceError: {x} is not defined")
  | .member t key => do
    let o ← t.eval σ
    match o with
    | .obj fs => pure ((fs.lookup key).getD .undef)
    | .arr xs =>
      if key = "length" then pure (.num xs.length)
      else match key.toNat? with
        | some i => pure (xs[i]?.getD .undef)
        | none => pure .undef
    | .str s => if key = "length" then pure (.num s.length) else pure .undef
    | .undef => throw (.str s!"TypeError: cannot read property {key} of undefined")
    | .null => throw (.str s!"TypeError: cannot read property {key} of null")
    | _ => pure .undef

/-- The table oracle (sec-annex-d-ssr-executable): an expression fragment is evaluated by
    looking its text up in `exprs`; the context pattern of an each block must be an identifier.
    The items of a collection are those of sec-each-block-runtime: the elements of an array
    (each.collection.array), the code points of a string (each.collection.iterable), the
    properties `0` to `length - 1` of an object with a `length` (each.collection.array-like,
    for a `length` that is an integer, a Boolean or a string of digits), and none for any other
    value (each.collection.other); objects of the table are never iterable. -/
def tableOracle (exprs : List (String × Term)) : SsrOracle JVal (List (String × JVal)) where
  eval σ js :=
    match exprs.lookup js.text with
    | some t => t.eval σ
    | none => .error (.str s!"svelte-model: no term for the expression {js.text}")
  toStr v := .ok v.toStr
  toBoolean := JVal.truthy
  isNullish := JVal.isNullish
  iterate v :=
    match v with
    | .arr xs => .ok xs
    | .str s => .ok (s.toList.map (fun c => .str (String.singleton c)))
    | .obj fs =>
      match fs.lookup "length" with
      | some len =>
        let n : Nat := match len with
          | .num i => i.toNat
          | .bool b => if b then 1 else 0
          | .str t => t.trimAscii.toString.toNat?.getD 0
          | _ => 0
        .ok ((List.range n).map (fun i => (fs.lookup (toString i)).getD .undef))
      | none => .ok []
    | .fn _ => .error (.str "svelte-model: the length of a function is not modelled")
    | _ => .ok []
  bindItem σ ctx idx x i :=
    let σ1 := match ctx with
      | some p => (p.text.trimAscii.toString, x) :: σ
      | none => σ
    .ok (match idx with
      | some n => (n, .num i) :: σ1
      | none => σ1)

/-! ## From the abstract syntax to the subset -/

/-- The parts of a text run: decoded text and expression tags (sec-expression-tag-runtime). -/
inductive RunItem where
  | part (p : Part)
  | node (n : Node)

/-- Groups the nodes of a fragment into text runs (the maximal sequences of text nodes and
    expression tags, sec-expression-tag-runtime) and other nodes, without comments
    (markup.comment.removed). -/
def groupRuns : List Node → List (Sum (List Part) Node)
  | [] => []
  | n :: ns =>
    let rest := groupRuns ns
    let addPart (p : Part) : List (Sum (List Part) Node) :=
      match rest with
      | .inl ps :: rest' => .inl (p :: ps) :: rest'
      | _ => .inl [p] :: rest
    match n with
    | .text t => addPart (.text t.data)
    | .expressionTag t => addPart (.expr t.expr)
    | .comment _ => rest
    | n => .inr n :: rest

/-- The value of an attribute of the subset (sec-attributes-syntax, sec-evaluateattributevalue):
    no value, a text-only value, a single expression (attr.eval.single-expression), or several
    chunks (attr.eval.concatenation). -/
def ofAttrValue : AttrValue → AttrV
  | .boolean => .bool
  | .expression e _ _ => .expr e
  | .chunks _ [.text _ d _] => .text d
  | .chunks _ [.expression e _] => .expr e
  | .chunks _ cs => .concat (cs.map (fun c => match c with
      | .text _ d _ => .text d
      | .expression e _ => .expr e))

/-- An attribute of the subset, or an error for what the subset does not contain: an event
    attribute (sec-iseventattribute: a name that starts with `on` and a single expression), or an
    attribute whose lowercased name is a name of the subset (`plainAttrName`,
    sec-annex-d-ssr-render); `tadmList` checks the rest of `attrSem`. -/
def ofAttrItem : AttrItem → Except String TAttr
  | .attribute a =>
    match a.value.singleExpression? with
    | some e => if a.name.startsWith "on" && a.name.length > 2 then .ok (.event a.name e)
      else if plainAttrName (lowerS a.name.toList) then .ok (.attr a.name (ofAttrValue a.value))
      else .error s!"attribute {a.name} is not in the subset"
    | none =>
      if plainAttrName (lowerS a.name.toList) then .ok (.attr a.name (ofAttrValue a.value))
      else .error s!"attribute {a.name} is not in the subset"
  | .spread _ _ => .error "spread attributes are not in the subset"
  | .directive _ => .error "directives are not in the subset"
  | .attach _ _ => .error "attach tags are not in the subset"

/-- The template subset of a fragment (sec-annex-d-ssr-render), after the removal of comments;
    the fragment is taken as it is after white space processing (sec-cleanfragmentnodes).
    `fuel` bounds the depth. -/
def ofFragment : Nat → List Node → Except String (List T)
  | 0, _ => .error "fragment too deep"
  | k + 1, ns =>
    (groupRuns ns).mapM (fun g => match g with
      | .inl ps => .ok (.run ps)
      | .inr (.element e) =>
        if e.form != .regular then .error s!"element {e.name} is not a regular element"
        else do
          let as ← e.attributes.mapM ofAttrItem
          let cs ← ofFragment k e.children
          pure (.element e.name as cs)
      | .inr (.ifBlock b) => do
        let alt ← ofFragment k (b.alternate.getD [])
        let branches ← b.branches.mapM (fun br => do
          let body ← ofFragment k br.body
          pure (br.test, body))
        pure (match branches.reverse with
          | [] => .run []
          | (t, c) :: earlier =>
            earlier.foldl (fun acc (t', c') => .ifB t' c' [acc]) (.ifB t c alt))
      | .inr (.eachBlock b) =>
        if b.key.isSome then .error "keyed each blocks are not in the subset"
        else do
          let body ← ofFragment k b.body
          let fb ← ofFragment k (b.fallback.getD [])
          pure (.each b.expression b.context (b.index.map (·.name)) body fb)
      | .inr (.keyBlock b) => do
        let body ← ofFragment k b.body
        pure (.key b.expression body)
      | .inr _ => .error "this node is not in the subset")

/-! ## JSON output -/

mutual
/-- The JSON form of a DOM node: `["#text", data]`, `["#comment", data]` or
    `[name, {attributes}, [listeners], [children]]` (sec-annex-d-ssr-executable). -/
def nodeJson : DNode (Listener JVal) → Json
  | .text d => .arr #[.str "#text", .str (String.ofList d)]
  | .comment d => .arr #[.str "#comment", .str (String.ofList d)]
  | .element n as ls cs =>
    .arr #[.str (String.ofList n),
      Json.mkObj (as.map (fun (k, v) => (String.ofList k, Json.str (String.ofList v)))),
      .arr (ls.map (fun l => Json.mkObj [("type", .str l.type), ("capture", .bool l.capture),
        ("handler", l.handler.toJson)])).toArray,
      .arr (nodesJson cs).toArray]
/-- The JSON form of a list of DOM nodes (sec-annex-d-ssr-executable). -/
def nodesJson : List (DNode (Listener JVal)) → List Json
  | [] => []
  | n :: ns => nodeJson n :: nodesJson ns
end

/-- The JSON form of a hydration action (sec-annex-d-ssr-executable). -/
def actionJson : HAction → Json
  | .claim => .str "claim"
  | .setText => .str "setText"
  | .setAttr => .str "setAttr"
  | .removeAttr => .str "removeAttr"
  | .createText s => Json.mkObj [("createText", .str (String.ofList s))]
  | .createBlock => .str "createBlock"
  | .remove k => Json.mkObj [("remove", .num (Lean.JsonNumber.fromNat k))]

/-! ## Commands -/

/-- The input of `ssr` and `hydrate`: the fragment (SvelteCore abstract syntax), the scope and
    the expression table (sec-annex-d-ssr-executable). -/
structure Input where
  fragment : List T
  scope : List (String × JVal)
  exprs : List (String × Term)

/-- Reads the input object `{"fragment": [...], "scope": {...}, "exprs": {...}}` (sec-annex-d-ssr-executable). -/
def readInput (j : Json) : Except String Input := do
  let fragJ ← j.getObjVal? "fragment"
  let frag : List Node ← Lean.fromJson? fragJ
  let ts ← ofFragment 256 frag
  let scope ← match j.getObjVal? "scope" with
    | .ok (.obj kvs) => kvs.toArray.toList.mapM (fun (k, v) => (JVal.ofJson 64 v).map (fun x => (k, x)))
    | _ => pure []
  let exprs ← match j.getObjVal? "exprs" with
    | .ok (.obj kvs) => kvs.toArray.toList.mapM (fun (k, v) => (Term.ofJson 64 v).map (fun t => (k, t)))
    | _ => pure []
  pure ⟨ts, scope, exprs⟩

/-- `svelte-model ssr` (sec-annex-d-ssr-executable): `{"body": html, "tree": [...],
    "client": [...], "admissible": b}`, where `tree` is the server tree (with the hydration
    markers), `client` the DOM that the client mounts, and `admissible` whether the template is
    admissible (`tadmList`), so that the theorems apply; or `{"exception": value}`. -/
def runSsr (j : Json) : Except String Json := do
  let inp ← readInput j
  let O := tableOracle inp.exprs
  let adm := tadmList inp.fragment
  match ssrTree O inp.scope inp.fragment, mount O inp.scope inp.fragment with
  | .ok tree, client =>
    let clientJ := match client with
      | .ok d => Json.arr (nodesJson d).toArray
      | .error v => Json.mkObj [("exception", v.toJson)]
    pure (Json.mkObj [("body", .str (String.ofList (serList tree))),
      ("tree", .arr (nodesJson tree).toArray), ("client", clientJ), ("admissible", .bool adm)])
  | .error v, _ => pure (Json.mkObj [("exception", v.toJson)])

/-- `svelte-model hydrate` (sec-annex-d-ssr-executable): the input of `ssr` with `html` (the
    children of the target, as HTML; by default the model's own server output) and `recover`
    (default true); the output is `{"outcome": "hydrated", "dom": [...], "log": [...]}`,
    `{"outcome": "recovered", "dom": [...], "warnings": [...]}` or
    `{"outcome": "failed", "error": ..., "warnings": [...]}`. -/
def runHydrate (j : Json) : Except String Json := do
  let inp ← readInput j
  let O := tableOracle inp.exprs
  let html ← match j.getObjVal? "html" with
    | .ok (.str s) => pure s.toList
    | _ => match ssrBody O inp.scope inp.fragment with
      | .ok b => pure b
      | .error _ => pure []
  let recover := match j.getObjVal? "recover" with
    | .ok (.bool b) => b
    | _ => true
  let target : List (DNode (Listener JVal)) := parseHtml html
  let warn (ws : List String) : Json := .arr (ws.map Json.str).toArray
  match hydrate O inp.scope inp.fragment target recover with
  | .hydrated dom log =>
    pure (Json.mkObj [("outcome", .str "hydrated"), ("dom", .arr (nodesJson dom).toArray),
      ("stripped", .arr (nodesJson (stripList dom)).toArray),
      ("log", .arr (log.map actionJson).toArray)])
  | .recovered dom ws =>
    pure (Json.mkObj [("outcome", .str "recovered"), ("dom", .arr (nodesJson dom).toArray),
      ("warnings", warn ws)])
  | .failed e ws =>
    let ej := match e with
      | .user v => Json.mkObj [("exception", v.toJson)]
      | .hydrationFailed => .str "hydration_failed"
    pure (Json.mkObj [("outcome", .str "failed"), ("error", ej), ("warnings", warn ws)])

/-- The commands of SvelteSSR (sec-annex-d-core-executable). -/
def ssrCommands : List Command :=
  [{ name := "ssr", summary := "server rendering of a template subset with a value table (sec-annex-d-ssr-executable)", run := runSsr },
   { name := "hydrate", summary := "hydration of HTML by a template subset with a value table (sec-annex-d-ssr-executable)", run := runHydrate }]

end SvelteSSR
