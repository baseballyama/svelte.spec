/-
  Annex D.7 (SvelteSSR), work package 00-front-15: the language of server rendering and its evaluation
  (conformance.profile.ssr, sec-ssr, sec-rendercomponent, sec-ssr-construct-output).

  This file has what the specification (`Pkg00Front15Spec.lean`) and the renderer (`Pkg00Front15Render.lean`) share:

  * `Nd`: the nodes of a template after CleanFragmentNodes, with every construct of the table of
    sec-ssr-construct-output, and `Prog`: the components and the snippets;
  * `Host`: JavaScript. An expression, a script, a call and an assignment are computations on an abstract store
    `σ` (`Mo`): they can change it, and they can throw. The console, the state variables, the contexts, the
    registered `onDestroy` callbacks and the hydratable table are in that store. The host may depend on the mode of
    the render: reading an `await` expression throws `await_invalid` in mode sync and gives the settled value in
    mode async;
  * the evaluation of text runs, attribute values, start tags, props and scopes. Start tags are those of
    `Pkg11Bindings04`: `startTag` (attributes, spread attributes, `class:`, `style:`, `bind:`) is applied to the
    values of the expressions, which `asks` evaluates first, each once and in document order, but for those that give the content of the element (`isLate`).
-/
import SvelteSSR.Pkg11Bindings04Elements
import SvelteSSR.FullApi
import SvelteStatic.UnifiedNames

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel startTag contentOf findE dataOf childSel matchesSel
  addSelected isSpread staticText valueAttr keyOf)
open SvelteRender.BindEventsExt (serverNo)

set_option autoImplicit false

variable {V σ : Type}

/-! ## The language -/

/-- An item of the start tag of an element: an attribute, a directive, a spread attribute or a binding, or an item that
    is not evaluated on the server and gives no output: `use:`, `transition:`, `in:`, `out:`, `animate:` and attach tags
    (use.server, transition.server, attach.server). -/
inductive Item where
  | of (i : BItem)
  | quiet (e : Js)
deriving Repr, Inhabited

/-- An item of the start tag of a component element (sec-component-props): `quiet` is `bind:this` or an attach tag. -/
inductive CItem where
  | attr (name : String) (v : AVal)
  | spread (e : Js)
  | bind (name : String) (b : BExpr)
  | quiet (e : Js)
deriving Repr, Inhabited

/-- The `failed` or `pending` property of a boundary: none, a snippet block or an attribute. -/
inductive SProp where
  | none
  | snip (sid : Nat)
  | attr (e : Js)
deriving Repr, Inhabited

/-- A node of a fragment. White space and comments are those that CleanFragmentNodes leaves (sec-cleanfragmentnodes):
    `comment` occurs with `preserveComments` only. `hash` is the scope class of an element (sec-css-output). `wrap` is
    the wrapper of a component element with custom properties (sec-component-custom-properties-server), around that
    element, in the namespace of its position. `silent` stands for `svelte:window`, `svelte:document`, `svelte:body` and `svelte:options`. `slot` is a `slot`
    element of a legacy component; `svelte:component` and `svelte:self` are component elements, and the content for a slot is
    a snippet whose parameter is the pattern of its `let:` directives. -/
inductive Nd where
  | text (parts : List TPart)
  | comment (d : Str)
  | html (e : Js)
  | elem (ns : Ns) (tag : String) (items : List Item) (hash : Option String) (kids : List Nd)
  | dyn (ns : Ns) (tag : Js) (items : List Item) (hash : Option String) (kids : List Nd)
  | ifb (test : Js) (cons : List Nd) (alt : List Nd)
  | each (coll : Js) (ctx : Option Js) (index : Option String) (key : Option Js) (body : List Nd) (fallback : List Nd)
  | key (e : Js) (body : List Nd)
  | await (e : Js) (pending : List Nd) (thenPat : Option Js) (thenBody : List Nd) (catchPat : Option Js)
      (catchBody : List Nd)
  | snippet (name : String) (sid : Nat)
  | const (pat : Js) (init : Js)
  | decl (stmt : Js)
  | debug (es : List Js)
  | render (callee : Js) (args : List Js) (optional : Bool)
  | comp (name : Js) (dynamic : Bool) (items : List CItem) (snips : List (String × Nat)) (kids : Option Nat)
  | slot (name : String) (items : List CItem) (fallback : List Nd)
  | wrap (ns : Ns) (props : List (String × AVal)) (kids : List Nd)
  | boundary (pending failed : SProp) (kids : List Nd)
  | head (kids : List Nd)
  | title (parts : List TPart)
  | silent (items : List Item)
deriving Inhabited

/-- A snippet: a snippet block, or the content of a component element (sec-snippet-block, component.props.children).
    `group` are the snippets declared next to it. -/
structure SnipD where
  params : Option Js
  body : List Nd
  group : List (String × Nat)
deriving Inhabited

/-- A component: its template, and its effective style sheet if it is compiled with `css: "injected"`
    (sec-css-output-injected-server). Its script is part of the host. -/
structure CompD where
  body : List Nd
  css : Option Str
deriving Inhabited

/-- A program. -/
structure Prog where
  comps : List CompD
  snips : List SnipD
deriving Inhabited

/-! ## JavaScript -/

/-- A computation of JavaScript code on the store, which keeps the store when it throws. -/
def Mo (σ V α : Type) := σ → Except (Err V) α × σ

instance : Monad (Mo σ V) where
  pure a := fun s => (.ok a, s)
  bind x f := fun s => match x s with
    | (.ok a, s') => f a s'
    | (.error e, s') => (.error e, s')

/-- A conversion without effects. -/
def lift {α : Type} (r : R V α) : Mo σ V α := fun s => (r, s)

/-- Throw a JavaScript value. -/
def throwV {α : Type} (v : V) : Mo σ V α := fun s => (.error (.js v), s)

/-- What server rendering needs of JavaScript and of the scripts of the components:

* `S`: conversions and tests of values (`BCtx`); its `eval`, `list`, `bind`, `bindParams`, `invoke` and
  `transformError` are not used;
* `ev sc e`: the value of an expression in a scope; `call f vs`: the call of a function;
* `pat`, `params`: BindingInitialization of a pattern and of the parameters of a snippet; `list`: EachCollectionToList;
  `decl`: the bindings of a declaration tag (sec-evaluatedeclarationtag);
* `snip sid own sc`: the value of the snippet `sid` that closes over `sc` in the instance `own`; `snip?` reads it back;
  `raw? v`: the function that gives the HTML of a snippet made with `createRawSnippet` (snippet.raw.server);
  `comp? v`: the component that a value is;
* `slotOf sc n`: the content that the instance with the scope `sc` got for its slot `n`; `obj ps`: the object with the
  properties `ps`;
* `code c`: the runtime error with the code `c`; `notFn v`: the TypeError of calling `v`;
* `ignore v`: the call of the `then` method of a thenable with a function that does nothing (await.server.rejection);
* `log vs`: what a debug tag does (debug.server);
* `transform`: the `transformError` option, with the wait for a Promise that it returns
  (svelte-boundary.server.transform-promise);
* `script cid own ps`: the instance script of the component `cid` with the props object `ps`: the scope of its template
  (sec-component-instantiation-server); `finals`: the values of its bindable props at the end;
  `assign sc e v`: the assignment of `v` to the expression of a binding;
* `plain h`: the text that a user agent shows for the markup `h` without elements. -/
structure Host (V σ : Type) where
  S : BCtx V
  ev : Scope V → Js → Mo σ V V
  call : V → List V → Mo σ V V
  pat : Scope V → Js → V → Mo σ V (List (String × V))
  params : Scope V → Js → List V → Mo σ V (List (String × V))
  list : V → Mo σ V (List V)
  decl : Scope V → Js → Mo σ V (List (String × V))
  snip : Nat → Nat → Scope V → V
  snip? : V → Option (Nat × Nat × Scope V)
  raw? : V → Option (List V → Mo σ V String)
  comp? : V → Option Nat
  slotOf : Scope V → String → Option V
  obj : List (String × V) → V
  code : String → V
  notFn : V → V
  ignore : V → Mo σ V Unit
  log : List V → Mo σ V Unit
  transform : Option (V → Mo σ V V)
  script : Nat → Nat → List (String × V) → Mo σ V (Scope V)
  finals : Nat → Scope V → Mo σ V (List (String × V))
  assign : Scope V → Js → V → Mo σ V Unit
  plain : Str → Str

/-! ## Text runs and attribute values -/

/-- EvaluateTextRun (sec-evaluatetextrun): the texts and the Strings of the values, evaluated in order. -/
def run (H : Host V σ) (sc : Scope V) : List TPart → Mo σ V String
  | [] => pure ""
  | .text s :: ps => do
    let r ← run H sc ps
    pure (s ++ r)
  | .expr e :: ps => do
    let v ← H.ev sc e
    let s ← lift (H.S.text v)
    let r ← run H sc ps
    pure (s ++ r)

/-- The text of parts, and the value that they are for the comparison of an option (html.select.server-compare): the
    value of a single expression tag, not converted, or the text. -/
def runVal (H : Host V σ) (sc : Scope V) : List TPart → Mo σ V (String × V)
  | [.expr e] => do
    let v ← H.ev sc e
    let s ← lift (H.S.text v)
    pure (s, v)
  | ps => do
    let s ← run H sc ps
    pure (s, H.S.ofString s)

/-- EvaluateAttributeValue (sec-evaluateattributevalue) for the attributes of component elements
    (component.props.attribute-value). -/
def aval (H : Host V σ) (sc : Scope V) : AVal → Mo σ V V
  | .bool => pure H.S.true_
  | .text s => pure (H.S.ofString s)
  | .expr e => H.ev sc e
  | .concat ps => do
    let s ← run H sc ps
    pure (H.S.ofString s)

/-- The values of a list of expressions, in order. -/
def evs (H : Host V σ) (sc : Scope V) : List Js → Mo σ V (List V)
  | [] => pure []
  | e :: es => do
    let v ← H.ev sc e
    let vs ← evs H sc es
    pure (v :: vs)

/-! ## Start tags -/

/-- What a start tag asks of JavaScript: the value of an expression, or the result of the getter that an expression
    gives (bind.server.function). -/
inductive Ask where
  | ev (e : Js)
  | get (g : Js)
deriving Repr, Inhabited

/-- The name of the k-th value of a start tag. No JavaScript identifier has it. -/
def slot (k : Nat) : String := "%" ++ toString k

/-- The expression that reads the k-th value. -/
def slotE (k : Nat) : Js := { (default : Js) with text := slot k }

/-- Name the expressions of the parts of a value, from the number `k`. -/
def nameParts : Nat → List TPart → List TPart × List Ask
  | _, [] => ([], [])
  | k, .text s :: ps => ((.text s :: (nameParts k ps).1), (nameParts k ps).2)
  | k, .expr e :: ps => ((.expr (slotE k) :: (nameParts (k + 1) ps).1), .ev e :: (nameParts (k + 1) ps).2)

/-- Name the expressions of an attribute value. -/
def nameVal (k : Nat) : AVal → AVal × List Ask
  | .bool => (.bool, [])
  | .text s => (.text s, [])
  | .expr e => (.expr (slotE k), [.ev e])
  | .concat ps => (.concat (nameParts k ps).1, (nameParts k ps).2)

/-- Whether the server does not evaluate a binding (bind.server.omitted, bind.server.file-value, bind.server.group). -/
def silentBind (tag : String) (items : List BItem) (name : String) : Bool :=
  serverNo.contains name || (name == "value" && tag == "input" && staticText "type" items == some "file") ||
    (name == "group" && (valueAttr items).isNone)

/-- Name the expressions of an item. An event attribute (event.server.omitted) and a silent binding ask for nothing. -/
def nameItem (silent : String → Bool) (k : Nat) : BItem → BItem × List Ask
  | .plain (.attr n v) => (.plain (.attr n (nameVal k v).1), (nameVal k v).2)
  | .plain (.classAttr v c) => (.plain (.classAttr (nameVal k v).1 c), (nameVal k v).2)
  | .plain (.styleAttr v) => (.plain (.styleAttr (nameVal k v).1), (nameVal k v).2)
  | .plain (.classDir n e) => (.plain (.classDir n (slotE k)), [.ev e])
  | .plain (.styleDir n v i) => (.plain (.styleDir n (nameVal k v).1 i), (nameVal k v).2)
  | .plain (.event t e) => (.plain (.event t e), [])
  | .spread e => (.spread (slotE k), [.ev e])
  | .bind n b =>
    if silent n then (.bind n b, []) else (.bind n (.place (slotE k)), [match b with
      | .place e => .ev e
      | .fn g _ => .get g])

/-- An item whose values are asked for last, because it gives the content of the element (ssr.single-pass): the
    `value` attribute and `bind:value` of a `textarea`, and the bindings of `contenteditable` elements. -/
def isLate (tag : String) : BItem → Bool
  | .plain (.attr n _) => tag == "textarea" && n == "value"
  | .bind n _ => (tag == "textarea" && n == "value") || ["innerHTML", "innerText", "textContent"].contains n
  | _ => false

/-- Name the expressions of the items; the questions with their numbers, first those that are not late. -/
def nameItems (tag : String) (silent : String → Bool) :
    Nat → List BItem → List BItem × List (Nat × Ask) × List (Nat × Ask)
  | _, [] => ([], [], [])
  | k, i :: is =>
    let r := nameItem silent k i
    let q := (List.range r.2.length).zipWith (fun j a => (k + j, a)) r.2
    let rest := nameItems tag silent (k + r.2.length) is
    (r.1 :: rest.1, if isLate tag i then (rest.2.1, q ++ rest.2.2) else (q ++ rest.2.1, rest.2.2))

/-- Ask for the values, in order. -/
def answers (H : Host V σ) (sc : Scope V) : List (Nat × Ask) → Mo σ V (Scope V)
  | [] => pure []
  | (k, a) :: as => do
    let v ← match a with
      | .ev e => H.ev sc e
      | .get g => do
        let f ← H.ev sc g
        H.call f []
    let r ← answers H sc as
    pure ((slot k, .val v) :: r)

/-- The host for a start tag whose expressions are names of values. -/
def named (S : BCtx V) : BCtx V :=
  { S with eval := fun sc e => match sc.lookup e.text with
      | some (.val v) => .ok v
      | _ => .error (.model "start tag: a value is missing") }

/-- The items that the server evaluates. -/
def active : List Item → List BItem
  | [] => []
  | .of i :: is => i :: active is
  | .quiet _ :: is => active is

/-- The name in the output and the text of a static attribute, one with a text-only value or no value
    (attr.runtime.static), but for the attributes with requirements of their own (sec-attribute-runtime-server). -/
def staticOut (ns : Ns) (name : String) : BItem → Option (String × String)
  | .plain (.attr n v) =>
    let nm := keyOf ns n
    if nm == "defaultvalue" || nm == "defaultchecked" || (nm == "value" && (name == "textarea" || name == "select")) then none
    else match v with
      | .bool => some (nm, "")
      | .text s => some (nm, s)
      | _ => none
  | _ => none

/-- On an element without spread attributes, a static attribute is output as its text, without SerializeAttribute
    (attr.server.serialize): `data-x` as `data-x=""`, and `hidden="x"` with its value. -/
def withStatic (S : BCtx V) (ns : Ns) (name : String) (dyn : Bool) (is : List BItem) (t : Start V) : Start V :=
  if dyn || is.any isSpread then t
  else { t with entries := t.entries.map fun e => match (is.filterMap (staticOut ns name)).lookup e.name with
    | some s => if e.bound then e else { e with val := S.ofString s, out := some s }
    | none => e }

/-- The start tag of an element (sec-attribute-runtime-server, sec-bind-server-rendering): its items, evaluated in
    document order (but for `isLate`), give `Pkg11Bindings04.startTag`, with the static attributes of `withStatic`. -/
def tag (H : Host V σ) (ns : Ns) (name : String) (dyn : Bool) (items : List Item) (sc : Scope V) :
    Mo σ V (Start V) := do
  let is := active items
  let n := nameItems name (silentBind name is) 0 is
  let vs ← answers H sc (n.2.1 ++ n.2.2)
  let t ← lift (startTag (named H.S) ns name dyn n.1 vs []).1
  pure (withStatic H.S ns name dyn is t)

/-- The attributes of an element: those of its start tag, with `selected` for a chosen option, and with the scope
    class (sec-css-output). -/
def attrsOf (name : String) (hash : Option String) (t : Start V) (on : Bool) : List (Str × Str) :=
  let d := addSelected on (dataOf name t)
  dAttrs (match hash with
    | none => d
    | some h => { d with classes := some ((d.classes.getD []).filter (· != h) ++ [h]) })

/-- Whether an option is selected (html.select.server, html.select.server-compare, bind.server.select): its value is that
    of its `value` attribute, or `v`, that of its content. -/
def chosen (S : BCtx V) (name : String) (sel : Option (Sel V)) (t : Start V) (v : Option V) : Bool :=
  name == "option" && (match sel, ((findE "value" t.entries).map (·.val)).or v with
    | some s, some w => matchesSel S s w
    | _, _ => false)

/-- How the content of an element is output: not at all (a void element), as the text or the markup that the start tag gives
    (`contentOf`), as parts (a raw text element, or an option whose value is its content), as text only (a content that
    the HTML parser reads as text: that of an element with escapable raw text, svelte-element.server.rcdata, and that of a
    `svelte:element` with the name of a raw text element), or as nodes. -/
inductive Kids where
  | void
  | given (c : String × Bool)
  | parts (ps : List TPart)
  | plain
  | nodes

/-- The parts of a content that is text only. -/
def partsOf : List Nd → Option (List TPart)
  | [] => some []
  | [.text ps] => some ps
  | _ => none

/-- The names of the elements of HTML whose content the parser reads as escapable raw text. -/
def rcdata (ns : Ns) (name : String) : Bool := ns == .html && (name == "title" || name == "textarea")

/-- How the content of an element is output (`Kids`). -/
def kidsOf (ns : Ns) (name : String) (t : Start V) (kids : List Nd) : Kids :=
  if voidIn ns name.toList then .void
  else match contentOf name kids.isEmpty t with
    | some c => .given c
    | none =>
      if rcdata ns name then .plain
      else match partsOf kids with
        | some ps =>
          if rawIn ns name.toList || (name == "option" && (findE "value" t.entries).isNone) then .parts ps else .nodes
        | none => if rawIn ns name.toList then .plain else .nodes

/-- The text that a start tag gives as content. For a `textarea` it has the line feed that the HTML parser drops
    (`Pkg11Bindings04.guardLF`), which is a matter of serialization here. -/
def givenText (name : String) (c : String × Bool) : Str :=
  if name == "textarea" && c.2 then dropLF c.1.toList else c.1.toList

/-- The tag name of `svelte:element` for a truthy value (sec-svelte-element-server): its String, or the runtime error
    `dynamic_element_invalid_tag` (svelte-element.server.invalid-tag). -/
def tagName (H : Host V σ) (v : V) : Mo σ V String := do
  let t ← lift (H.S.text v)
  if SvelteStatic.Unified.dashedName t.toList then pure t else throwV (H.code "dynamic_element_invalid_tag")

/-! ## Scopes -/

/-- The bindings of the snippet blocks of a fragment (snippet.scope.hoisting). -/
def snipBinds (H : Host V σ) (own : Nat) (sc : Scope V) : List Nd → Scope V
  | [] => []
  | .snippet n sid :: ns => (n, .val (H.snip sid own sc)) :: snipBinds H own sc ns
  | _ :: ns => snipBinds H own sc ns

/-- EvaluateConstTags (sec-evaluateconsttags): the const tags and the declaration tags of a fragment in source order. -/
def consts (H : Host V σ) (sc : Scope V) : List Nd → Mo σ V (Scope V)
  | [] => pure sc
  | .const p i :: ns => do
    let v ← H.ev sc i
    let bs ← H.pat sc p v
    consts H (valBinds bs ++ sc) ns
  | .decl d :: ns => do
    let bs ← H.decl sc d
    consts H (valBinds bs ++ sc) ns
  | _ :: ns => consts H sc ns

/-- The scope of the nodes of a fragment (sec-scopes-runtime). -/
def fragSc (H : Host V σ) (own : Nat) (sc : Scope V) (ns : List Nd) : Mo σ V (Scope V) := do
  let s ← consts H sc ns
  pure (snipBinds H own s ns ++ s)

/-- The scope of an item of an each block (each.server, each.render). -/
def itemSc (H : Host V σ) (sc : Scope V) (ctx : Option Js) (idx : Option String) (x : V) (i : Nat) :
    Mo σ V (Scope V) := do
  let bs ← match ctx with
    | none => pure []
    | some p => H.pat sc p x
  pure (valBinds bs ++ (match idx with
    | none => []
    | some n => [(n, .val (H.S.index i))]) ++ sc)

/-- The scope of a clause with a pattern (await.server.value). -/
def patSc (H : Host V σ) (sc : Scope V) (p : Option Js) (v : V) : Mo σ V (Scope V) := do
  let bs ← match p with
    | none => pure []
    | some p => H.pat sc p v
  pure (valBinds bs ++ sc)

/-- The scope of the body of a snippet (snippet.server, snippet.scope.recursion). -/
def snipSc (H : Host V σ) (own : Nat) (clo : Scope V) (d : SnipD) (vs : List V) : Mo σ V (Scope V) := do
  let c := d.group.map (fun g => (g.1, Bind.val (H.snip g.2 own clo))) ++ clo
  let bs ← match d.params with
    | none => pure []
    | some ps => H.params c ps vs
  pure (valBinds bs ++ c)

/-! ## Component elements -/

/-- A binding of a component element whose value is undefined, so that the child can assign it (bindable.server.writeback):
    the expression, or the setter. -/
inductive Back (V : Type) where
  | place (name : String) (e : Js)
  | fn (name : String) (set : V)

/-- Define a property of a props object; a later definition replaces an earlier one (sec-component-props). -/
def put (ps : List (String × V)) (p : String × V) : List (String × V) := ps.filter (·.1 != p.1) ++ [p]

/-- The props of attributes and spread attributes, in document order (sec-component-props step 2). -/
def attrProps (H : Host V σ) (sc : Scope V) : List CItem → List (String × V) → Mo σ V (List (String × V))
  | [], ps => pure ps
  | .attr n v :: is, ps => do
    let w ← aval H sc v
    attrProps H sc is (put ps (n, w))
  | .spread e :: is, ps => do
    let v ← H.ev sc e
    let qs ← lift (H.S.props v)
    attrProps H sc is (qs.foldl put ps)
  | _ :: is, ps => attrProps H sc is ps

/-- The props of the bindings (sec-component-props step 3), and those whose value is undefined. -/
def bindProps (H : Host V σ) (sc : Scope V) :
    List CItem → List (String × V) → List (Back V) → Mo σ V (List (String × V) × List (Back V))
  | [], ps, bs => pure (ps, bs)
  | .bind n (.place e) :: is, ps, bs => do
    let v ← H.ev sc e
    bindProps H sc is (put ps (n, v)) (if H.S.isUndefined v then bs ++ [.place n e] else bs)
  | .bind n (.fn g s) :: is, ps, bs => do
    let f ← H.ev sc g
    let k ← H.ev sc s
    let v ← H.call f []
    bindProps H sc is (put ps (n, v)) (if H.S.isUndefined v then bs ++ [.fn n k] else bs)
  | _ :: is, ps, bs => bindProps H sc is ps bs

/-- Whether the element has an attribute named `children` (component.props.children-attribute). -/
def hasChildren : List CItem → Bool
  | [] => false
  | .attr n _ :: is => n == "children" || hasChildren is
  | _ :: is => hasChildren is

/-- The props object of a component element (sec-component-props): attributes and spread attributes, bindings, the snippet
    blocks, and the content as `children`. -/
def props (H : Host V σ) (own : Nat) (sc : Scope V) (items : List CItem) (snips : List (String × Nat))
    (kids : Option Nat) : Mo σ V (List (String × V) × List (Back V)) := do
  let ps ← attrProps H sc items []
  let r ← bindProps H sc items ps []
  let qs := (snips.map fun s => (s.1, H.snip s.2 own sc)) ++ (match kids with
    | some k => if hasChildren items then [] else [("children", H.snip k own sc)]
    | none => [])
  pure (qs.foldl put r.1, r.2)

/-- The component of a component element: none for a nullish value of a dynamic one (component.dynamic.server). -/
def callee (H : Host V σ) (sc : Scope V) (name : Js) (dynamic : Bool) : Mo σ V (Option Nat) := do
  let v ← H.ev sc name
  if dynamic && H.S.nullish v then pure none
  else match H.comp? v with
    | some c => pure (some c)
    | none => throwV (H.notFn v)

/-- Assign the final values of the bindable props of a child to the bindings that were undefined
    (bindable.server.writeback); whether one was assigned. -/
def writeBack (H : Host V σ) (sc : Scope V) (finals : List (String × V)) : List (Back V) → Mo σ V Bool
  | [] => pure false
  | b :: bs => do
    let on ← match b with
      | .place n e => (match finals.lookup n with
        | some v => if H.S.isUndefined v then pure false else do
          H.assign sc e v
          pure true
        | none => pure false)
      | .fn n k => (match finals.lookup n with
        | some v => if H.S.isUndefined v then pure false else do
          let _ ← H.call k [v]
          pure true
        | none => pure false)
    let r ← writeBack H sc finals bs
    pure (on || r)

/-- What follows the template of an instance: the values of its bindable props go to the parent. -/
def after (H : Host V σ) (cid : Nat) (sc : Scope V) (psc : Scope V) (bs : List (Back V)) : Mo σ V Bool := do
  let fs ← H.finals cid sc
  writeBack H psc fs bs

/-- The declarations of the custom properties of a component element (css.custom-property.server). -/
def customProps (H : Host V σ) (sc : Scope V) : List (String × AVal) → Mo σ V Str
  | [] => pure []
  | (n, v) :: ps => do
    let w ← aval H sc v
    let s ← if H.S.nullish w || H.S.string? w == some "" then pure [] else do
      let t ← lift (H.S.text w)
      pure ((n ++ ": " ++ t ++ ";").toList)
    let r ← customProps H sc ps
    pure (if s.isEmpty then r else if r.isEmpty then s else s ++ ' ' :: r)

/-- The wrapper element of a component element with custom properties, with the declarations `ds`
    (css.custom-property.server): its namespace, name and attributes. -/
def wrapper (ns : Ns) (ds : Str) : Ns × Str × List (Str × Str) :=
  match ns with
  | .svg => (.svg, "g".toList, [("style".toList, ds)])
  | ns => (ns, "svelte-css-wrapper".toList, [("style".toList, "display: contents; ".toList ++ ds)])

/-! ## Render tags and boundaries -/

/-- What a render tag renders: a snippet with its arguments, or nothing (render.server). -/
def target (H : Host V σ) (sc : Scope V) (f : Js) (args : List Js) (optional : Bool) :
    Mo σ V (Option (V × List V)) := do
  let v ← H.ev sc f
  if optional && H.S.nullish v then pure none
  else do
    let vs ← evs H sc args
    pure (some (v, vs))

/-- The value of the `pending` or `failed` property of a boundary, none without one. -/
def sprop (H : Host V σ) (own : Nat) (sc : Scope V) : SProp → Mo σ V (Option V)
  | .none => pure none
  | .snip sid => pure (some (H.snip sid own sc))
  | .attr e => do
    let v ← H.ev sc e
    pure (some v)

/-- The String that a raw snippet gives (snippet.raw.server): trimmed. -/
def rawHtml (f : List V → Mo σ V String) (vs : List V) : Mo σ V Str := do
  let s ← f vs
  pure s.trimAscii.toString.toList

/-! ## Jobs and the store of a render -/

/-- What server rendering does, one step after the other. `own` is the number of the component instance in whose template a
    fragment is written.

* `frag`: a fragment in the scope around it; `nodes`: nodes in the scope of their fragment; `node`: one node;
* `rows`: the items of an each block, from the i-th on;
* `elem`: an element with a known name (`dyn`: of a `svelte:element`);
* `call`: a snippet with its arguments;
* `inst`: an instance of a component with its props, for a parent with the scope `psc` and the bindings `bs`;
* `tmpl`: the template of the instance `own`. -/
inductive Job (V : Type) where
  | frag (own : Nat) (sc : Scope V) (ns : List Nd)
  | nodes (own : Nat) (sc : Scope V) (ns : List Nd)
  | node (own : Nat) (sc : Scope V) (n : Nd)
  | rows (own : Nat) (sc : Scope V) (ctx : Option Js) (idx : Option String) (body : List Nd) (xs : List V) (i : Nat)
  | elem (own : Nat) (sc : Scope V) (ns : Ns) (name : String) (dyn : Bool) (items : List Item) (hash : Option String)
      (kids : List Nd)
  | call (v : V) (args : List V)
  | inst (cid : Nat) (ps : List (String × V)) (parent : Nat) (psc : Scope V) (bs : List (Back V))
  | tmpl (own : Nat) (sc : Scope V) (body : List Nd)

/-- The state of a render apart from its output: the store of JavaScript, the number of the next instance, the instances
    one of whose bindings a child has assigned during the rendering of their template (sec-server-bind-rerender), and the
    components with injected styles that have been rendered. -/
structure World (σ : Type) where
  st : σ
  next : Nat := 0
  dirty : List Nat := []
  styles : List Nat := []

/-- The store after JavaScript code ran. -/
def World.put (w : World σ) (s : σ) : World σ := { w with st := s }

/-- The state when an instance of the component `cid` is created (css.injected.server: each component once). -/
def World.enter (w : World σ) (cid : Nat) (css : Bool) : World σ :=
  { w with next := w.next + 1, styles := if css && !w.styles.contains cid then w.styles ++ [cid] else w.styles }

/-- The state when the template of the instance `own` is rendered from the start. -/
def World.fresh (w : World σ) (own : Nat) : World σ := { w with dirty := w.dirty.filter (· != own) }

/-- The state after a child assigned a binding of the instance `own`, if it did. -/
def World.assigned (w : World σ) (own : Nat) (on : Bool) : World σ :=
  if on then { w with dirty := own :: w.dirty } else w

end SvelteSSR.Pkg00Front15
