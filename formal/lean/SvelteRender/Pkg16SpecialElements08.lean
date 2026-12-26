/-
  Annex D.6 (SvelteRender), package 16-special-elements-08: the namespace in which `svelte:element`
  creates its element (sec-svelteelementnamespace, sec-elementcreationnamespace,
  sec-createdynamicelement).

  The machine of this file instantiates and updates the element tree of a program directly on the
  abstract syntax (`SvelteCore.Node`): regular elements, `svelte:element`, if, each, await and key
  blocks, snippet blocks, render tags, component elements with content, `svelte:boundary` and
  `svelte:head`. It reuses the static contexts of the lowering of `render` (`Unify.FCtx` with `below`,
  `inside` and `resetC`, `Unify.fragNs`, `Unify.clsU`, `Unify.elemNs`, `Rows.rootCtxCo`), the values of
  attributes (`attrValue`) and steps 2 to 5 of ElementCreationNamespace (`creationNs`), and adds what
  `render` leaves out: an `xmlns` attribute whose value is not a text (step 1), namespaces that are any
  String, and the namespace as a part of the node, which an update of the node does not change.

  * `planOf` says what a node instantiates in a scope; `mN` creates it, `uN` updates an instance to it.
  * `occ` lists the `svelte:element`s that an instance shows, each with the constructs that enclose it.
  * `staticNs` is SvelteElementNamespace as the specification writes it: a walk over these enclosing
    constructs. The machine does not use it: it hands the namespace down in its context.

  The theorems are in SvelteRender/Pkg16SpecialElements08Theorems.lean. Texts, `{@html}` markup and the
  attributes other than `this` and `xmlns` have no part in the namespace and are left out.
-/
import SvelteRender.RowsOptions
import SvelteRender.Attrs

namespace SvelteRender.Pkg16SpecialElements08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

/-! ## Namespaces and the `xmlns` attribute -/

/-- The HTML namespace (sec-namespaces). -/
def htmlUri : String := "http://www.w3.org/1999/xhtml"
/-- The SVG namespace (sec-namespaces, sec-svelteelementnamespace step 1.a). -/
def svgUri : String := "http://www.w3.org/2000/svg"
/-- The MathML namespace (sec-namespaces, sec-svelteelementnamespace step 1.b). -/
def mathUri : String := "http://www.w3.org/1998/Math/MathML"

/-- The URI of a namespace (sec-namespaces). -/
def nsUri : Ns → String
  | .html => htmlUri
  | .svg => svgUri
  | .mathml => mathUri

/-- Steps 1.a to 1.c of SvelteElementNamespace (sec-svelteelementnamespace): the static namespace that a
    text value of `xmlns` gives (svelte-element.ns.xmlns, svelte-element.ns.xmlns-other). -/
def nsOfText (t : String) : Ns := if t = svgUri then .svg else if t = mathUri then .mathml else .html

/-- What the algorithms read of the `xmlns` attribute of a `svelte:element`: no attribute, a text value,
    or a value that is not a text (sec-svelteelementnamespace step 1, sec-elementcreationnamespace step
    1). -/
inductive Xm where
  | none
  | text (t : String)
  | expr
deriving Repr, DecidableEq, Inhabited

/-- The value of the attribute named `xmlns` of a start tag (sec-svelteelementnamespace step 1); a spread
    attribute is not an attribute of that name. -/
def xmlnsAttr (attrs : List AttrItem) : Option AVal :=
  attrs.findSome? fun a => match a with
    | .attribute a => if a.name == "xmlns" then some (avalOf a.value) else none
    | _ => none

/-- The kind of an `xmlns` attribute (sec-svelteelementnamespace step 1). -/
def xmOf : Option AVal → Xm
  | none => .none
  | some (.text t) => .text t
  | some _ => .expr

/-- The tag expression of a `svelte:element` (sec-svelte-element-static-semantics): the single expression
    that is the value of its `this` attribute, else the first chunk of the value. -/
def thisVal (attrs : List AttrItem) : Option AVal :=
  attrs.findSome? fun a => match a with
    | .attribute a => if a.name == "this" then match avalOf a.value with
        | .expr e => some (.expr e)
        | .text t => some (.text t)
        | .concat (.text t :: _) => some (.text t)
        | .concat (.expr e :: _) => some (.expr e)
        | _ => none
      else none
    | _ => none

/-! ## Scopes and programs -/

/-- A snippet: its name, its parameters (`none` without parameters) and its body
    (sec-snippet-block). -/
structure Snip where
  name : String
  params : Option Js
  body : List Node

/-- A binding of the template scope (sec-scopes-runtime): a value, or a snippet with the snippets
    declared beside it, the static context and the namespace of the fragment that declares it, and the
    scope it closes over (snippet.scope.closure, snippet.scope.recursion). -/
inductive Bnd (V : Type) where
  | val (v : V)
  | snip (s : Snip) (group : List Snip) (f : FCtx) (fns : Ns) (clo : List (String × Bnd V))

/-- A scope, innermost binding first (sec-resolvebinding). -/
abbrev Sc (V : Type) := List (String × Bnd V)

/-- The scope as the evaluation of expressions sees it (sec-algorithm-runtime-semantics); a snippet is
    not a value of the oracle. -/
def plain {V : Type} (sc : Sc V) : Scope V := sc.map fun (n, b) => match b with
  | .val v => (n, .val v)
  | .snip .. => (n, .snip 0 [])

/-- Values as bindings (sec-template-declarations). -/
def valsOf {V : Type} (bs : List (String × V)) : Sc V := bs.map fun (n, v) => (n, .val v)

/-- The bindings of the snippets of a fragment, visible in the whole fragment (snippet.scope.hoisting). -/
def hoist {V : Type} (group : List Snip) (f : FCtx) (fns : Ns) (clo : Sc V) : Sc V :=
  group.map fun s => (s.name, .snip s group f fns clo)

/-- The snippet blocks of a list of nodes (sec-snippet-block). -/
def snipsOf (nodes : List Node) : List Snip := nodes.filterMap fun nd => match nd with
  | .snippetBlock b => some { name := b.name.name, params := paramsOf b.parameters, body := b.body }
  | _ => none

/-- A component (sec-component-instantiation): its props with their fallback expressions, and its
    template. -/
structure Comp where
  name : String
  props : List (String × Option Js)
  fragment : List Node

/-- A program (sec-compile-options): the components, and the compile options with which every one of them
    is compiled. -/
structure Env where
  comps : List Comp
  co : Rows.CompileRun := {}

/-! ## What a node instantiates -/

/-- What a block shows (sec-blocks): the branch with a number, the content for a key (sec-createkeyblock),
    the item with a key (sec-createeachblock), the items of an each block, or the content of
    `svelte:head`. -/
inductive Sel (V : Type) where
  | idx (n : Nat)
  | val (v : V)
  | item (k : V)
  | items
  | head

/-- Whether a block keeps its content (sec-updatebranchslot: if.update.same-branch, key.same). -/
def sameSel {V : Type} (C : RCtx V) : Sel V → Sel V → Bool
  | .idx a, .idx b => a == b
  | .val a, .val b => C.sameValueZero a b
  | .head, .head => true
  | _, _ => false

/-- What a node instantiates in a scope, before its content is instantiated (sec-instantiatefragment):

* `none`: nothing that the model shows, or a `svelte:element` whose tag is falsy
  (svelte-element.falsy);
* `el`: a regular element with its name, the namespace in which it is created, and the context, kind and
  nodes of its content;
* `dyn`: the element of a `svelte:element`: its `xmlns` attribute, its static namespace, its tag, the
  value of the `xmlns` attribute when it is not a text, and the context and nodes of its content;
* `block`: the content of a block, of `svelte:boundary` or of `svelte:head`;
* `each`: the items of an each block with their scopes and keys, and its body;
* `tmpl`: the template of a component or the body of a snippet, with its scope and context. -/
inductive Plan (V : Type) where
  | none
  | el (name : String) (ens : Ns) (f : FCtx) (cls : Markup.Cls) (kids : List Node)
  | dyn (x : Xm) (sns : Ns) (tag : String) (xv : Option V) (f : FCtx) (kids : List Node)
  | block (sel : Sel V) (sc : Sc V) (f : FCtx) (pk : PKind) (kids : List Node)
  | each (items : List (Sc V × V)) (body : List Node)
  | tmpl (sc : Sc V) (f : FCtx) (kids : List Node)

section
variable {V : Type} (E : Env) (C : RCtx V) (rc : Js → Option (String × List Js × Bool))

/-- The scope of a fragment: its const tags in source order, then its snippets (sec-scopes-runtime,
    const.value, snippet.scope.hoisting). -/
def constSc : Sc V → List Node → R V (Sc V)
  | sc, [] => pure sc
  | sc, .constTag t :: ns => do
    let v ← C.eval (plain sc) t.init
    let bs ← C.bind (plain sc) t.pattern v
    constSc (valsOf bs ++ sc) ns
  | sc, _ :: ns => constSc sc ns

/-- The scope of the nodes of a fragment whose namespace is `fns` (sec-scopes-runtime). -/
def fragSc (sc : Sc V) (f : FCtx) (fns : Ns) (nodes : List Node) : R V (Sc V) := do
  let s ← constSc C sc nodes
  pure (hoist (snipsOf nodes) f fns s ++ s)

/-- The value of an `xmlns` attribute that is not a text (EvaluateAttributeValue,
    sec-elementcreationnamespace step 1.a); none for a text or without the attribute. -/
def xvOf (sc : Sc V) : Option AVal → R V (Option V)
  | none => pure none
  | some (.text _) => pure none
  | some a => do
    let v ← attrValue C (plain sc) a
    pure (some v)

/-- ElementCreationNamespace (sec-elementcreationnamespace) for a `svelte:element` with the static
    namespace `sns`, the tag `t`, and the value `xv` of its `xmlns` attribute when that is not a text:
    step 1 with the value (svelte-element.ns.dynamic-xmlns), else steps 2 to 5 (`creationNs`). -/
def createNs (sns : Ns) (t : String) : Option V → R V String
  | some v => if C.nullish v then pure htmlUri else C.text v
  | none => pure (nsUri (creationNs sns t))

/-- The branch of an if block that is shown, with its number (sec-createifblock). -/
def pickBranch (sc : Sc V) (alt : List Node) : Nat → List IfBranch → R V (Nat × List Node)
  | i, [] => pure (i, alt)
  | i, b :: bs => do
    let v ← C.eval (plain sc) b.test
    if C.truthy v then pure (i, b.body) else pickBranch sc alt (i + 1) bs

/-- The static namespace of a `svelte:element` as the lowering computes it (sec-svelteelementnamespace):
    from a text `xmlns`, else the namespace that its context hands down (`FCtx.seNs`). -/
def snsOf (f : FCtx) : Xm → Ns
  | .text t => nsOfText t
  | _ => f.seNs

/-- What a `svelte:element` instantiates (sec-createsvelteelement step 4, sec-createdynamicelement). -/
def planDyn (sc : Sc V) (f : FCtx) (e : Element) : R V (Plan V) :=
  match thisVal e.attributes with
  | none => throw (.model "svelte:element: the tag must be a text or an expression")
  | some a => do
    let v ← attrValue C (plain sc) a
    if C.truthy v then
      match C.string? v with
      | none => throw (.model "svelte:element: the tag is not a String")
      | some t => do
        let xv ← xvOf C sc (xmlnsAttr e.attributes)
        let x := xmOf (xmlnsAttr e.attributes)
        pure (.dyn x (snsOf f x) t xv { f.resetC (snsOf f x) with seNs := snsOf f x } e.children)
    else pure .none

/-- The scope of a component (sec-props-rune): each declared prop is the attribute, the snippet prop, or
    the fallback (props.read.value, component.props.snippets, props.fallback.undefined). -/
def propSc (d : Comp) (vals : List (String × V)) (snips : Sc V) : R V (Sc V) :=
  mapR (fun (n, dflt) =>
    let fallback : R V (String × Bnd V) := match dflt with
      | some e => do
        let v ← C.eval [] e
        pure (n, Bnd.val v)
      | none => pure (n, Bnd.val C.undefined)
    match vals.lookup n with
    | some v => if C.isUndefined v then fallback else pure (n, Bnd.val v)
    | none => match snips.lookup n with
      | some b => pure (n, b)
      | none => fallback) d.props

/-- Whether a node is a snippet block (sec-snippet-block). -/
def isSnippet : Node → Bool
  | .snippetBlock _ => true
  | _ => false

/-- What a component element instantiates (sec-component-instantiation): the template of the component,
    compiled with its own options; the content of the element is the snippet `children`
    (component.props.children). -/
def planComp (sc : Sc V) (f : FCtx) (fns : Ns) (e : Element) : R V (Plan V) :=
  match checkComp (E.comps.map (·.name)) e, compProps e.attributes, E.comps.find? (·.name == e.name) with
  | .ok _, .ok ps, some d => do
    let vals ← mapR (fun (n, a) => do
      let v ← attrValue C (plain sc) a
      pure (n, v)) ps
    let group := snipsOf e.children
    let snips := if passesContent f.preserve e.attributes e.children then
        (hoist group f fns sc).filter (·.1 != "children") ++ [("children",
          Bnd.snip { name := "children", params := none, body := e.children.filter (!isSnippet ·) }
            group f fns sc)]
      else hoist group f fns sc
    let s ← propSc C d vals snips
    pure (.tmpl s (Rows.rootCtxCo E.co d.fragment) d.fragment)
  | .error m, _, _ | _, .error m, _ => throw (.model m)
  | _, _, none => throw (.model "unknown component")

/-- What a render tag instantiates (sec-renderrendertag): the body of the snippet, in the static context
    of the fragment that declares it (sec-svelteelementnamespace step 2.a). -/
def planRender (sc : Sc V) (js : Js) : R V (Plan V) :=
  match rc js with
  | none => throw (.model "unsupported render tag")
  | some (fn, args, opt) => match sc.lookup fn with
    | some (.snip s group f fns clo) => do
      let vs ← mapR (C.eval (plain sc)) args
      let clo' := hoist group f fns clo ++ clo
      let bs ← match s.params with
        | none => pure []
        | some ps => C.bindParams (plain clo') ps vs
      pure (.tmpl (valsOf bs ++ clo') (f.resetC fns) s.body)
    | some (.val v) => if opt && C.nullish v then pure .none else throw (.model "render tag: not a snippet")
    | none => throw (.model "render tag: unknown snippet")

/-- What an each block instantiates (sec-createeachblock): the scope and the key of each item, or the
    else fragment. The key of an item of an unkeyed block is its index (sec-eachitemkey). -/
def planEach (sc : Sc V) (f : FCtx) (b : EachBlock) : R V (Plan V) := do
  let v ← C.eval (plain sc) b.expression
  let xs ← C.list v
  let items ← mapR (fun (x, i) => do
    let bs ← match b.context with
      | none => pure []
      | some p => C.bind (plain sc) p x
    let s : Sc V := valsOf bs ++ (match b.index with
      | some n => [(n.name, Bnd.val (C.index i))]
      | none => []) ++ sc
    let k ← match b.key with
      | some k => C.eval (plain s) k
      | none => pure (C.index i)
    pure (s, k)) (indexed xs 0)
  if b.key.isSome && hasDup C.sameValueZero (items.map (·.2)) then throw (.js C.duplicateKey)
  else if items.isEmpty then pure (.block (.idx 0) sc f .block (b.fallback.getD []))
  else pure (.each items b.body)

/-- What an await block instantiates (sec-createawaitblock). -/
def planAwait (sc : Sc V) (f : FCtx) (b : AwaitBlock) : R V (Plan V) := do
  let v ← C.eval (plain sc) b.expression
  let st ← C.awaitState v
  let clause (i : Nat) (c : Option AwaitClause) (w : V) : R V (Plan V) := do
    let bs ← match c.bind (·.pattern) with
      | none => pure []
      | some p => C.bind (plain sc) p w
    pure (.block (.idx i) (valsOf bs ++ sc) f .block ((c.map (·.body)).getD []))
  match st with
  | .pending => pure (.block (.idx 0) sc f .block (b.pending.getD []))
  | .value w => clause 1 b.thenClause w
  | .rejected w => if b.catchClause.isSome then clause 2 b.catchClause w else throw (.js w)

/-- The context of the content of `svelte:head` (sec-svelte-head): the namespace of its fragment is HTML;
    SvelteElementNamespace does not stop at it (sec-svelteelementnamespace step 2). -/
def headCtx (f : FCtx) : FCtx :=
  { cls := { seCls := clsOfNs f.optNs }, optNs := f.optNs, seNs := f.seNs, preserve := f.preserve }

/-- What an element node instantiates (sec-instantiatefragment). -/
def planElement (sc : Sc V) (f : FCtx) (fns : Ns) (e : Element) : R V (Plan V) :=
  match e.form with
  | .regular =>
    -- ns.element: ElementNamespace
    let cls := clsU f.cls e.name e.children
    let ens := elemNs e.name fns f.encl
    pure (.el e.name ens (f.inside e.name ens (ofM (Markup.childNs e.name cls))) cls e.children)
  | .special .element => planDyn C sc f e
  | .component => planComp E C sc f fns e
  | .special .boundary =>
    if !e.attributes.isEmpty then throw (.model "unsupported: attributes of svelte:boundary")
    else pure (.block (.idx 0) sc f .block (e.children.filter fun nd => match nd with
      | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
      | _ => true))
  | .special .head => pure (.block .head sc (headCtx f) (.fixed .html) (e.children.filter (!isTitleNode ·)))
  | .options | .special .window | .special .document | .special .body => pure .none
  | _ => throw (.model s!"unsupported element {e.name}")

/-- What a node of a fragment with the namespace `fns` instantiates in the scope `sc`
    (sec-instantiatefragment step 2.a). -/
def planOf (sc : Sc V) (f : FCtx) (fns : Ns) : Node → R V (Plan V)
  | .element e => planElement E C sc f fns e
  | .ifBlock b => do
    let r ← pickBranch C sc (b.alternate.getD []) 0 b.branches
    pure (.block (.idx r.1) sc f .block r.2)
  | .eachBlock b => planEach C sc f b
  | .awaitBlock b => planAwait C sc f b
  | .keyBlock b => do
    let v ← C.eval (plain sc) b.expression
    pure (.block (.val v) sc f .block b.body)
  | .renderTag t => planRender C rc sc t.expr
  | .declarationTag _ => throw (.model "unsupported: a declaration tag")
  | _ => pure .none

end

/-! ## Instances -/

/-- The instance of a node (sec-effects), with the elements that it shows. The identity of an element is
    a number that no other element of the run has.

* `elem`: the element of a regular element, with its name in the template and its namespace;
* `dyn`: the element of a `svelte:element`: its `xmlns` attribute, the namespace in which it was created,
  its tag, and the current value of the `xmlns` attribute when it is not a text;
* `block`: the content of a block (an item of an each block is a block in the block of the items);
* `tmpl`: the template of a component or the body of a snippet, with the `namespace` option of the
  component that the template or the snippet is written in. -/
inductive Inst (V : Type) where
  | none
  | elem (id : Nat) (name : String) (ns : Ns) (kids : List (Inst V))
  | dyn (id : Nat) (x : Xm) (ns : String) (tag : String) (xv : Option V) (kids : List (Inst V))
  | block (sel : Sel V) (kids : List (Inst V))
  | tmpl (opt : Ns) (kids : List (Inst V))

/-- The monad of the machine: the next identity, and exceptions (sec-algorithm-completions). -/
abbrev M (V : Type) := StateT Nat (R V)

/-- A new identity (markup.element.create). -/
def fresh {V : Type} : M V Nat := fun c => .ok (c, c + 1)

/-- An evaluation in the machine (sec-algorithm-completions). -/
def ev {V α : Type} (r : R V α) : M V α := fun c => match r with
  | .ok a => .ok (a, c)
  | .error e => .error e

/-- Takes the item with a key out of the items of an each block (sec-createeachblock step 3.d.v:
    each.keyed.reuse): its key, its content and the other items. -/
def takeKey {V : Type} (C : RCtx V) (k : V) : List (Inst V) → Option (V × List (Inst V) × List (Inst V))
  | [] => none
  | .block (.item k') ks :: r =>
    if C.sameValueZero k' k then some (k', ks, r)
    else match takeKey C k r with
      | some (a, b, c) => some (a, b, .block (.item k') ks :: c)
      | none => none
  | x :: r => match takeKey C k r with
    | some (a, b, c) => some (a, b, x :: c)
    | none => none

section
variable {V : Type} (E : Env) (C : RCtx V) (rc : Js → Option (String × List Js × Bool))

mutual
/-- Instantiate a fragment (sec-instantiatefragment): its namespace (sec-fragment-namespace), its scope,
    then its nodes in order. -/
def mF : Nat → Sc V → FCtx → PKind → List Node → M V (List (Inst V))
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, f, pk, nodes => do
    let s ← ev (fragSc C sc f (fragNs f.cls f.inh pk nodes) nodes)
    mL n s (f.below (fragNs f.cls f.inh pk nodes)) (fragNs f.cls f.inh pk nodes) nodes

/-- Instantiate the nodes of a fragment in order (markup.fragment.order). -/
def mL : Nat → Sc V → FCtx → Ns → List Node → M V (List (Inst V))
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, [] => pure []
  | n + 1, sc, f, fns, nd :: r => do
    let p ← ev (planOf E C rc sc f fns nd)
    let a ← mP n sc f p
    let b ← mL n sc f fns r
    pure (a :: b)

/-- Instantiate the items of an each block (each.render). -/
def mI : Nat → FCtx → List Node → List (Sc V × V) → M V (List (Inst V))
  | 0, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, [] => pure []
  | n + 1, f, body, (s, k) :: r => do
    let ks ← mF n s f .block body
    let b ← mI n f body r
    pure (.block (.item k) ks :: b)

/-- Create what a plan says (sec-instantiateregularelement; CreateDynamicElement,
    sec-createdynamicelement: the namespace is computed before the element is created). -/
def mP : Nat → Sc V → FCtx → Plan V → M V (Inst V)
  | 0, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, f, p => match p with
    | .none => pure .none
    | .el name ens f' cls kids => do
      let id ← fresh
      let ks ← mF n sc f' (.regular name cls) kids
      pure (.elem id name ens ks)
    | .dyn x sns t xv f' kids => do
      let ns ← ev (createNs C sns t xv)
      let id ← fresh
      let ks ← mF n sc f' (.fixed sns) kids
      pure (.dyn id x ns t xv ks)
    | .block sel s f' pk kids => do
      let ks ← mF n s f' pk kids
      pure (.block sel ks)
    | .each items body => do
      let ks ← mI n f body items
      pure (.block .items ks)
    | .tmpl s f' kids => do
      let ks ← mF n s f' .rootLike kids
      pure (.tmpl f'.optNs ks)
end

mutual
/-- Update the instance of a fragment in a new scope (sec-term-flush). -/
def uF : Nat → Sc V → FCtx → PKind → List Node → List (Inst V) → M V (List (Inst V))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, f, pk, nodes, is => do
    let s ← ev (fragSc C sc f (fragNs f.cls f.inh pk nodes) nodes)
    uL n s (f.below (fragNs f.cls f.inh pk nodes)) (fragNs f.cls f.inh pk nodes) nodes is

/-- Update the instances of the nodes of a fragment (sec-term-flush). -/
def uL : Nat → Sc V → FCtx → Ns → List Node → List (Inst V) → M V (List (Inst V))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, [], _ => pure []
  | n + 1, sc, f, fns, nd :: r, [] => mL E C rc n sc f fns (nd :: r)
  | n + 1, sc, f, fns, nd :: r, x :: xs => do
    let p ← ev (planOf E C rc sc f fns nd)
    let a ← uP n sc f p x
    let b ← uL n sc f fns r xs
    pure (a :: b)

/-- Update the items of an each block (sec-createeachblock step 3.d): an item with the key of an item that
    is shown keeps its content (each.keyed.reuse, each.unkeyed.positional). -/
def uI : Nat → FCtx → List Node → List (Sc V × V) → List (Inst V) → M V (List (Inst V))
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, [], _ => pure []
  | n + 1, f, body, (s, k) :: r, olds => match takeKey C k olds with
    | some (k', ks, rest) => do
      let ks' ← uF n s f .block body ks
      let b ← uI n f body r rest
      pure (.block (.item k') ks' :: b)
    | none => do
      let ks ← mF E C rc n s f .block body
      let b ← uI n f body r olds
      pure (.block (.item k) ks :: b)

/-- Update an instance to what a plan says: the element of a `svelte:element` is kept while its tag is the
    same String (svelte-element.tag-same), and then only the value of its attribute changes, not its
    namespace; everything that is not kept is created anew (`mP`). -/
def uP : Nat → Sc V → FCtx → Plan V → Inst V → M V (Inst V)
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, f, p, i => match p, i with
    | .el name ens f' cls kids, .elem id name0 ns0 ks =>
      if name0 = name ∧ ns0 = ens then do
        let ks' ← uF n sc f' (.regular name cls) kids ks
        pure (.elem id name0 ns0 ks')
      else mP E C rc n sc f (.el name ens f' cls kids)
    | .dyn x sns t xv f' kids, .dyn id x0 ns0 t0 _ ks =>
      if x0 = x ∧ t0 = t then do
        let ks' ← uF n sc f' (.fixed sns) kids ks
        pure (.dyn id x0 ns0 t0 xv ks')
      else mP E C rc n sc f (.dyn x sns t xv f' kids)
    | .block sel s f' pk kids, .block sel0 ks =>
      if sameSel C sel0 sel then do
        let ks' ← uF n s f' pk kids ks
        pure (.block sel0 ks')
      else mP E C rc n sc f (.block sel s f' pk kids)
    | .each items body, .block .items olds => do
      let ks ← uI n f body items olds
      pure (.block .items ks)
    | .tmpl s f' kids, .tmpl opt0 ks =>
      if opt0 = f'.optNs then do
        let ks' ← uF n s f' .rootLike kids ks
        pure (.tmpl opt0 ks')
      else mP E C rc n sc f (.tmpl s f' kids)
    | p, _ => mP E C rc n sc f p
end

/-! ## Runs -/

/-- A state of a run: the instance of the main component, and the next identity (sec-term-mount). -/
structure St (V : Type) where
  root : List (Inst V)
  next : Nat

/-- The recursion bound of the command. -/
def bound : Nat := 100000

/-- Mount the main component `d` with the props `bs` (sec-term-mount). -/
def start (d : Comp) (bs : List (String × V)) : R V (St V) :=
  match mF E C rc bound (valsOf bs) (Rows.rootCtxCo E.co d.fragment) .rootLike d.fragment 0 with
  | .ok (is, c) => .ok ⟨is, c⟩
  | .error e => .error e

/-- Update the main component to the props `bs` (sec-term-flush). -/
def step (d : Comp) (bs : List (String × V)) (s : St V) : R V (St V) :=
  match uF E C rc bound (valsOf bs) (Rows.rootCtxCo E.co d.fragment) .rootLike d.fragment s.root s.next with
  | .ok (is, c) => .ok ⟨is, c⟩
  | .error e => .error e

/-- The later states of a run whose states so far are `s :: h`, newest first; it ends at the first
    exception (sec-term-flush). -/
def runFrom (d : Comp) : St V → List (St V) → List (List (String × V)) → List (St V) × Option (Err V)
  | s, h, [] => (s :: h, none)
  | s, h, sc :: scs => match step E C rc d sc s with
    | .ok s' => runFrom d s' (s :: h) scs
    | .error e => (s :: h, some e)

/-- The states of a run for a list of props, newest first, and the exception that ended it. -/
def runAll (d : Comp) : List (List (String × V)) → List (St V) × Option (Err V)
  | [] => ([], none)
  | sc :: scs => match start E C rc d sc with
    | .ok s => runFrom E C rc d s [] scs
    | .error e => ([], some e)

/-- The states of a run of the main component `d`, newest first (sec-term-mount, sec-term-flush). -/
inductive Run (d : Comp) : List (St V) → Prop where
  | mount {sc : List (String × V)} {s : St V} : start E C rc d sc = .ok s → Run d [s]
  | flush {sc : List (String × V)} {s s' : St V} {h : List (St V)} :
      Run d (s :: h) → step E C rc d sc s = .ok s' → Run d (s' :: s :: h)

end

/-! ## The `svelte:element`s of an instance and the constructs around them -/

/-- A construct that encloses a node in its template (sec-svelteelementnamespace step 2): a regular element
    with its name and the namespace in which it is created, a `svelte:element` with its `xmlns` attribute,
    or a construct that step 2 passes over (a block, `svelte:boundary`, `svelte:head`). The constructs of
    step 2.a have no frame: the content of a component element and of a snippet block is a template of its
    own (`Inst.tmpl`), so the walk ends there with the `namespace` option, as at the root (step 3). -/
inductive Frame where
  | regular (name : String) (ns : Ns)
  | dynamic (x : Xm)
  | block
deriving Repr, DecidableEq

/-- Step 2 of SvelteElementNamespace (sec-svelteelementnamespace): the walk over the enclosing constructs,
    from the innermost outwards; `opt` is the namespace of the `namespace` option. -/
def ancNs (opt : Ns) : List Frame → Ns
  | [] => opt
  | .regular name ns :: _ => if name = "foreignObject" then .html else ns
  | .dynamic (.text t) :: _ => nsOfText t
  | .dynamic _ :: A => ancNs opt A
  | .block :: A => ancNs opt A

/-- **SvelteElementNamespace** (sec-svelteelementnamespace) for the `xmlns` attribute `x`, the enclosing
    constructs `A` and the `namespace` option `opt`. -/
def staticNs (opt : Ns) (x : Xm) (A : List Frame) : Ns :=
  match x with
  | .text t => nsOfText t
  | _ => ancNs opt A

/-- An element that a `svelte:element` shows (sec-createdynamicelement), with the `namespace` option of
    its component and the constructs that enclose it in its template. -/
structure Occ (V : Type) where
  opt : Ns
  anc : List Frame
  id : Nat
  x : Xm
  ns : String
  tag : String
  xv : Option V

mutual
/-- The elements that the `svelte:element`s of an instance show, in document order. -/
def occ {V : Type} (opt : Ns) (A : List Frame) : Inst V → List (Occ V)
  | .none => []
  | .elem _ name ns kids => occL opt (.regular name ns :: A) kids
  | .dyn id x ns tag xv kids => [⟨opt, A, id, x, ns, tag, xv⟩] ++ occL opt (.dynamic x :: A) kids
  | .block _ kids => occL opt (.block :: A) kids
  | .tmpl opt' kids => occL opt' [] kids
/-- `occ` for a list of instances. -/
def occL {V : Type} (opt : Ns) (A : List Frame) : List (Inst V) → List (Occ V)
  | [] => []
  | i :: is => occ opt A i ++ occL opt A is
end

mutual
/-- The identities of all elements of an instance, in document order. -/
def ids {V : Type} : Inst V → List Nat
  | .none => []
  | .elem id _ _ kids => [id] ++ idsL kids
  | .dyn id _ _ _ _ kids => [id] ++ idsL kids
  | .block _ kids | .tmpl _ kids => idsL kids
/-- `ids` for a list of instances. -/
def idsL {V : Type} : List (Inst V) → List Nat
  | [] => []
  | i :: is => ids i ++ idsL is
end

/-- The `svelte:element`s that a state of a run of the component `d` shows. -/
def St.occs {V : Type} (E : Env) (d : Comp) (s : St V) : List (Occ V) :=
  occL (Rows.resolveRun E.co d.fragment).ns [] s.root

/-! ## The DOM elements -/

/-- An element of the DOM as the command prints it: whether it is in `document.head`, its identity, its
    namespace and its local name, in lower case in the HTML namespace (sec-createdynamicelement step 2,
    sec-instantiateregularelement). -/
structure DomEl where
  inHead : Bool
  id : Nat
  ns : String
  name : String
deriving Repr, DecidableEq

/-- The local name of an element created with the name `t` in the namespace `ns`
    (sec-createdynamicelement step 2). -/
def localOf (ns t : String) : String := if ns = htmlUri then t.toLower else t

mutual
/-- The elements of an instance in document order. -/
def dom {V : Type} (h : Bool) : Inst V → List DomEl
  | .none => []
  | .elem id name ns kids => ⟨h, id, nsUri ns, localOf (nsUri ns) name⟩ :: domL h kids
  | .dyn id _ ns tag _ kids => ⟨h, id, ns, localOf ns tag⟩ :: domL h kids
  | .block .head kids => domL true kids
  | .block _ kids | .tmpl _ kids => domL h kids
/-- `dom` for a list of instances. -/
def domL {V : Type} (h : Bool) : List (Inst V) → List DomEl
  | [] => []
  | i :: is => dom h i ++ domL h is
end

end SvelteRender.Pkg16SpecialElements08
