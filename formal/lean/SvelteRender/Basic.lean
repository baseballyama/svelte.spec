/-
  Annex D.6 (SvelteRender): the core language of the client rendering model, the abstract DOM,
  and the abstract operations on JavaScript values that rendering uses.

  The template of a component (`SvelteCore.Fragment`) is lowered (`SvelteRender/Lower.lean`) to
  the core language `RNode` below, which keeps exactly what the client runtime semantics of
  chapters 02 and 09-16 need: text runs, elements with their attributes and directives, blocks,
  snippets, render tags, components, `svelte:element` and `svelte:boundary`. JavaScript stays
  opaque (`SvelteCore.Js`); its evaluation is the `RCtx` argument, which
  `SvelteRender/Oracle.lean` builds from the runtime oracle `SvelteCore.JsOracle`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore

namespace SvelteRender

open SvelteCore

/-! ## The core language -/

/-- The namespaces in which elements are created (sec-namespaces, ns.element). -/
inductive Ns where
  | html
  | svg
  | mathml
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A part of a text run or of an attribute value with several chunks: decoded text, or an
    expression (sec-evaluatetextrun, sec-evaluateattributevalue step 5). -/
inductive TPart where
  | text (s : String)
  | expr (e : Js)
deriving Repr, BEq, Inhabited

/-- An attribute value (sec-attributes-syntax, sec-evaluateattributevalue): no value (`true`),
    a text-only value (decoded), a single expression (quoted or not, attr.eval.single-expression),
    or several chunks (attr.eval.concatenation). -/
inductive AVal where
  | bool
  | text (s : String)
  | expr (e : Js)
  | concat (parts : List TPart)
deriving Repr, BEq, Inhabited

/-- An item of a start tag, as the client runtime applies it (sec-attribute-runtime-client,
    sec-class-attribute, sec-style-attribute, sec-class-directive-runtime,
    sec-style-directive-runtime, sec-event-attributes):
    a content attribute; the `class` attribute (`clsx` is true when its value is converted with
    ToClassValue, sec-toclassattribute); the `style` attribute; a `class:` directive; a `style:`
    directive (with the `important` modifier); an event attribute, which adds a listener. -/
inductive RAttr where
  | attr (name : String) (v : AVal)
  | classAttr (v : AVal) (clsx : Bool)
  | styleAttr (v : AVal)
  | classDir (name : String) (e : Js)
  | styleDir (name : String) (v : AVal) (important : Bool)
  | event (type : String) (e : Js)
deriving Repr, BEq, Inhabited

/-- A node of the core language. Each constructor is one construct of the template, after white
    space processing (sec-cleanfragmentnodes) and after consecutive text nodes and expression
    tags have been merged into text runs (sec-expression-tag-runtime):

* `text`: a text run (sec-evaluatetextrun);
* `html`: an HTML tag `{@html e}` (sec-html-tag);
* `element`: a regular element with its namespace (sec-instantiateregularelement,
  sec-elementnamespace);
* `dynamic`: `svelte:element` with its static namespace (SvelteElementNamespace,
  sec-svelteelementnamespace) and its tag expression (sec-createsvelteelement);
* `ifb`: an if block; an `{:else if}` chain is a nested `ifb` in `alt` (sec-createifblock);
* `each`: an each block with its collection, context pattern, index name, key expression, body
  and else fragment (sec-createeachblock);
* `key`: a key block (sec-createkeyblock);
* `await`: an await block with its pending fragment, then and catch clauses
  (sec-createawaitblock); `hasCatch` is false when there is no catch clause;
* `snippet`: a snippet block, renders nothing, binds `name` (sec-snippet-block); its body is in
  the snippet table of `Prog` under `sid`;
* `constTag`: a const tag (sec-const-tag);
* `render`: a render tag whose callee is the identifier `callee` (sec-render-tag);
* `comp`: a component element with its attribute props and snippet props
  (sec-component-elements, component.props.snippets, component.props.children);
* `boundary`: `svelte:boundary` with the snippet id of its `failed` snippet
  (sec-createboundary). -/
inductive RNode where
  | text (parts : List TPart)
  | html (e : Js)
  | element (ns : Ns) (tag : String) (attrs : List RAttr) (children : List RNode)
  | dynamic (ns : Ns) (tag : Js) (attrs : List RAttr) (children : List RNode)
  | ifb (test : Js) (cons : List RNode) (alt : List RNode)
  | each (coll : Js) (ctx : Option Js) (index : Option String) (key : Option Js)
      (body : List RNode) (fallback : List RNode)
  | key (e : Js) (body : List RNode)
  | await (e : Js) (pending : List RNode) (thenPat : Option Js) (thenBody : List RNode)
      (catchPat : Option Js) (catchBody : List RNode) (hasCatch : Bool)
  | snippet (name : String) (sid : Nat)
  | constTag (pat : Js) (init : Js)
  | render (callee : String) (args : List Js) (optional : Bool)
  | comp (name : String) (props : List (String × AVal)) (snippets : List (String × Nat))
  | boundary (failed : Option Nat) (children : List RNode)
deriving Repr, Inhabited

/-- A snippet block (sec-snippet-block): its parameter list (`none` without parameters), its
    body, and the snippets declared in the same fragment (name and id), which its body can
    render (snippet.scope.recursion). -/
structure SnipDef where
  params : Option Js
  body : List RNode
  group : List (String × Nat)
deriving Repr, Inhabited

/-- A component (sec-component-instantiation): the props it declares with `$props()` and their
    default values (sec-props-rune), and its template. -/
structure CompDef where
  props : List (String × Option Js)
  body : List RNode
deriving Repr, Inhabited

/-- A program: the snippet table and the components (by name) (sec-annex-d-render-core). -/
structure Prog where
  snippets : List (Nat × SnipDef)
  comps : List (String × CompDef)
deriving Repr, Inhabited

/-- The snippet with id `sid` (sec-annex-d-render-core). -/
def Prog.snip (P : Prog) (sid : Nat) : Option SnipDef := P.snippets.lookup sid

/-- The component named `name` (component.name.capitalized: components are resolved
    statically). -/
def Prog.comp (P : Prog) (name : String) : Option CompDef := P.comps.lookup name

/-! ## Scopes -/

/-- A binding of the template scope (sec-scopes-runtime): a value, or a snippet with the scope it
    closes over (snippet.scope.closure). -/
inductive Bind (V : Type) where
  | val (v : V)
  | snip (sid : Nat) (closure : List (String × Bind V))

/-- A scope: bindings, innermost first (sec-resolvebinding). -/
abbrev Scope (V : Type) := List (String × Bind V)

/-! ## Errors and the abstract operations on values -/

/-- An abrupt completion of rendering: a thrown JavaScript value (`?` of
    sec-algorithm-completions), or `model`, a situation outside the formalized subset (an
    unsupported construct, an exhausted recursion bound, an instance that does not match its
    template). -/
inductive Err (V : Type) where
  | js (v : V)
  | model (msg : String)

/-- The result of rendering (sec-annex-d-render-javascript). -/
abbrev R (V : Type) := Except (Err V)

/-- The state of the value of an await block when it is observed (sec-createawaitblock): a
    thenable that has not settled; a value for the then clause (a non-thenable value,
    await.non-thenable, or a fulfilment value, await.fulfilled); a rejection reason
    (await.rejected). -/
inductive AwaitState (V : Type) where
  | pending
  | value (v : V)
  | rejected (v : V)

/-- The operations on JavaScript values that client rendering uses, for an abstract type `V` of
    values. `SvelteRender/Oracle.lean` defines them from the runtime oracle `JsOracle V H` and a
    heap; the theorems of `SvelteRender/Theorems.lean` hold for every `RCtx`.

* `eval sc e`: Evaluate(e) in scope `sc` (sec-algorithm-runtime-semantics);
* `text v`: StringifyTextValue(v) (sec-stringifytextvalue);
* `truthy v`: ToBoolean(v); `nullish v`: v is undefined or null; `string? v`: v if it is a
  String;
* `list v`: the elements of EachCollectionToList(v) (sec-eachcollectiontolist);
* `bind sc p v`: BindingInitialization of pattern `p` with `v` (each.context-pattern,
  const.value, await.value-pattern); `bindParams sc ps vs`: the same for a parameter list
  (snippet.params.values);
* `sameValueZero`: SameValueZero (each.key.equality, key.equality); `strictEq`: IsStrictlyEqual
  (`===`, html-tag.update); `isUndefined v`: v is undefined (props.fallback.undefined);
* `classOf clsx v`: ToClassAttribute(ToClassValue(v)) if `clsx`, else ToClassAttribute(v)
  (sec-toclassvalue, sec-toclassattribute), `none` for no attribute;
* `awaitState v`: what the await block observes for v (IsThenable, sec-isthenable, and the
  settlement of the thenable);
* `index i`, `ofString s`, `true_`, `undefined`: values;
* `duplicateKey`: the runtime error each_key_duplicate (each.key.duplicate);
* `reset`: the reset function passed to a `failed` snippet (svelte-boundary.failed). -/
structure RCtx (V : Type) where
  eval : Scope V → Js → R V V
  text : V → R V String
  truthy : V → Bool
  nullish : V → Bool
  string? : V → Option String
  list : V → R V (List V)
  bind : Scope V → Js → V → R V (List (String × V))
  bindParams : Scope V → Js → List V → R V (List (String × V))
  sameValueZero : V → V → Bool
  strictEq : V → V → Bool
  isUndefined : V → Bool
  classOf : Bool → V → R V (Option String)
  awaitState : V → R V (AwaitState V)
  index : Nat → V
  ofString : String → V
  true_ : V
  undefined : V
  duplicateKey : V
  reset : V

/-! ## The abstract DOM -/

/-- The observable state of a DOM element apart from its children: its content attributes, as a
    list of names and values in source order of the attributes that set them (ApplyAttribute,
    sec-applyattribute; this is not the order of the attributes of the DOM element, which the
    spec leaves implementation-defined and the canonical DOM sorts), its class tokens
    (ClassTokenSet, sec-classtokenset; `none` when it has no `class` attribute), its inline style
    declarations (StyleDeclarations, sec-styledeclarations: property, value, important; `none`
    when it has no `style` attribute), and its event listeners (type and handler value,
    sec-event-attributes), which are opaque. -/
structure EData (V : Type) where
  attrs : List (String × String)
  classes : Option (List String)
  style : Option (List (String × String × Bool))
  listeners : List (String × V)

/-- A node of the abstract DOM, without identity: a `Text` node with its data, the nodes inserted
    by an HTML tag (kept as their markup, html-tag.insert), or an element with its namespace,
    local name, state and children. `render` (sec-instantiatefragment) produces a list of trees. -/
inductive Tree (V : Type) where
  | text (s : String)
  | raw (html : String)
  | elem (ns : Ns) (tag : String) (d : EData V) (children : List (Tree V))

/-- The identity of a DOM node: the generation of the mount or update that created it, and its
    position in the instance tree at creation. Two nodes with the same identity are the same
    DOM node (markup.element.create, each.keyed.reuse). -/
abbrev NodeId := Nat × List Nat

/-- The instance of a node of the core language: the state that the block effects of the client
    runtime keep (sec-effects) together with the DOM nodes they own, with their identities.

* `text`, `elem`: the DOM node of a text run, of an element;
* `raw id v s`: the nodes inserted by an HTML tag for the value `v`, whose String is `s`; `id` is
  the identity of these nodes, which an update keeps while the value is strictly equal to `v`
  (html-tag.update);
* `none`: a snippet block or a const tag, which own no DOM node;
* `ifb taken c`: an if block showing its consequent (`taken`) or its alternative;
* `each items fbOn fb`: an each block with its items (each an `item`) and, when `fbOn`, the
  content of its else fragment (sec-createeachblock);
* `item k c`: an each item with key `k` ([[Key]]) and content `c`;
* `key k c`: a key block with its current key;
* `await b c`: an await block showing its pending fragment (`b = 0`), its then clause (1) or its
  catch clause (2);
* `call sid c`: a render tag showing snippet `sid`;
* `comp c`: a component instance;
* `dyn t c`: `svelte:element` with its current tag (`none`: no element);
* `boundary f c`: a boundary, with `f = some e` once it has handled the exception `e` and shows
  its `failed` snippet (sec-boundaryfail). -/
inductive Inst (V : Type) where
  | text (id : NodeId) (s : String)
  | raw (id : NodeId) (v : V) (s : String)
  | elem (id : NodeId) (ns : Ns) (tag : String) (d : EData V) (children : List (Inst V))
  | none
  | ifb (taken : Bool) (content : List (Inst V))
  | each (items : List (Inst V)) (fbOn : Bool) (fallback : List (Inst V))
  | item (key : V) (content : List (Inst V))
  | key (k : V) (content : List (Inst V))
  | await (branch : Nat) (content : List (Inst V))
  | call (sid : Nat) (content : List (Inst V))
  | comp (content : List (Inst V))
  | dyn (tag : Option String) (content : List (Inst V))
  | boundary (failed : Option V) (content : List (Inst V))

mutual
/-- The DOM of an instance: the trees of the DOM nodes it owns, in document order, without their
    identities (sec-annex-d-render-dom). -/
def Inst.view {V : Type} : Inst V → List (Tree V)
  | .text _ s => [.text s]
  | .raw _ _ s => [.raw s]
  | .elem _ ns t d cs => [.elem ns t d (Inst.viewL cs)]
  | .none => []
  | .ifb _ c => Inst.viewL c
  | .each items _ fb => Inst.viewL items ++ Inst.viewL fb
  | .item _ c => Inst.viewL c
  | .key _ c => Inst.viewL c
  | .await _ c => Inst.viewL c
  | .call _ c => Inst.viewL c
  | .comp c => Inst.viewL c
  | .dyn _ c => Inst.viewL c
  | .boundary _ c => Inst.viewL c
/-- The DOM of a list of instances (sec-annex-d-render-dom). -/
def Inst.viewL {V : Type} : List (Inst V) → List (Tree V)
  | [] => []
  | x :: xs => Inst.view x ++ Inst.viewL xs
end

mutual
/-- Whether no boundary of an instance shows its `failed` snippet (sec-annex-d-render-dom). -/
def Inst.healthy {V : Type} : Inst V → Bool
  | .elem _ _ _ _ cs => Inst.healthyL cs
  | .ifb _ c => Inst.healthyL c
  | .each items _ fb => Inst.healthyL items && Inst.healthyL fb
  | .item _ c => Inst.healthyL c
  | .key _ c => Inst.healthyL c
  | .await _ c => Inst.healthyL c
  | .call _ c => Inst.healthyL c
  | .comp c => Inst.healthyL c
  | .dyn _ c => Inst.healthyL c
  | .boundary f c => f.isNone && Inst.healthyL c
  | _ => true
/-- `healthy` for a list of instances (sec-annex-d-render-dom). -/
def Inst.healthyL {V : Type} : List (Inst V) → Bool
  | [] => true
  | x :: xs => Inst.healthy x && Inst.healthyL xs
end

mutual
/-- The identities of the DOM nodes that an instance owns directly: its text nodes and elements,
    and those of the children of its elements, but not the nodes of blocks, render tags,
    components and `svelte:element`, which belong to those, nor the nodes of an HTML tag, which
    are replaced when its value changes (html-tag.update). An update keeps all of them
    (`uList_ownIds`); `Inst.ids` gives all identities (sec-annex-d-render-dom,
    markup.expression-tag.update, markup.element.create). -/
def Inst.ownIds {V : Type} : Inst V → List NodeId
  | .text id _ => [id]
  | .elem id _ _ _ cs => id :: Inst.ownIdsL cs
  | _ => []
/-- `ownIds` for a list of instances (sec-annex-d-render-dom). -/
def Inst.ownIdsL {V : Type} : List (Inst V) → List NodeId
  | [] => []
  | x :: xs => Inst.ownIds x ++ Inst.ownIdsL xs
end

mutual
/-- The identities of all the DOM nodes of an instance, including those of nested blocks, render
    tags, components, `svelte:element` and HTML tags (sec-annex-d-render-dom). -/
def Inst.ids {V : Type} : Inst V → List NodeId
  | .text id _ => [id]
  | .raw id _ _ => [id]
  | .elem id _ _ _ cs => id :: Inst.idsL cs
  | .none => []
  | .ifb _ c => Inst.idsL c
  | .each items _ fb => Inst.idsL items ++ Inst.idsL fb
  | .item _ c => Inst.idsL c
  | .key _ c => Inst.idsL c
  | .await _ c => Inst.idsL c
  | .call _ c => Inst.idsL c
  | .comp c => Inst.idsL c
  | .dyn _ c => Inst.idsL c
  | .boundary _ c => Inst.idsL c
/-- `ids` for a list of instances (sec-annex-d-render-dom). -/
def Inst.idsL {V : Type} : List (Inst V) → List NodeId
  | [] => []
  | x :: xs => Inst.ids x ++ Inst.idsL xs
end

end SvelteRender
