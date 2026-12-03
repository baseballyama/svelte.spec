/-
  Annex D.6 (SvelteRender): lowering of the abstract syntax of `SvelteCore` to the core language
  of the rendering model. Lowering performs the static steps that the client runtime semantics
  assume: white space processing (CleanFragmentNodes, sec-cleanfragmentnodes), text runs
  (sec-expression-tag-runtime), element namespaces (sec-elementnamespace), the classification of
  attributes (sec-attribute-runtime-client, sec-event-attributes-syntax), the snippet props of
  component elements (component.props.snippets, component.props.children) and of boundaries
  (svelte-boundary.snippet-props). Constructs outside the model are reported as errors.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Basic

namespace SvelteRender.Lower

open SvelteCore

/-- White space for white space processing (sec-whitespace). -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Whether a String is white space only (sec-whitespace). -/
def allWs (s : String) : Bool := s.all isWs

/-- Remove the white space at the start (sec-cleanfragmentnodes step 3). -/
def trimStartWs (s : String) : String := String.ofList (s.toList.dropWhile isWs)
/-- Remove the white space at the end (sec-cleanfragmentnodes step 3). -/
def trimEndWs (s : String) : String := String.ofList (s.toList.reverse.dropWhile isWs).reverse

/-- Whether a String starts with white space (sec-cleanfragmentnodes step 5). -/
def startsWs (s : String) : Bool := match s.toList with | c :: _ => isWs c | [] => false
/-- Whether a String ends with white space (sec-cleanfragmentnodes step 5). -/
def endsWs (s : String) : Bool := match s.toList.reverse with | c :: _ => isWs c | [] => false

/-- Whether a node is rendered in place (sec-cleanfragmentnodes step 1): not a comment, const
    tag, declaration tag, debug tag, snippet block, `svelte:head`, `svelte:window`,
    `svelte:document` or `svelte:body`. -/
def rendersInPlace : Node → Bool
  | .comment _ | .constTag _ | .declarationTag _ | .debugTag _ | .snippetBlock _ => false
  | .element e => match e.form with
    | .special .head | .special .window | .special .document | .special .body => false
    | _ => true
  | _ => true

/-- Whether a neighbour is an expression tag (sec-cleanfragmentnodes step 5). -/
def isExprTag : Option Node → Bool
  | some (.expressionTag _) => true
  | _ => false

/-- A text node with another value (sec-cleanfragmentnodes step 5). -/
def withText (n : Node) (s : String) : Node :=
  match n with
  | .text t => .text { t with data := s }
  | n => n

/-- Steps 3-5 of CleanFragmentNodes (sec-cleanfragmentnodes) on the nodes that render in place. -/
def cleanWs (removable : Bool) (ns : List Node) : List Node :=
  -- step 3: trim the edges
  let dropLead := ns.dropWhile (fun n => match n with | Node.text t => allWs t.data | _ => false)
  let ns1 : List Node := match dropLead with
    | Node.text t :: rest => Node.text { t with data := trimStartWs t.data } :: rest
    | l => l
  let dropTrail := ns1.reverse.dropWhile
    (fun n => match n with | Node.text t => allWs t.data | _ => false)
  let ns2 : List Node := (match dropTrail with
    | Node.text t :: rest => Node.text { t with data := trimEndWs t.data } :: rest
    | l => l).reverse
  -- step 5
  let arr := ns2.toArray
  let out := (List.range arr.size).filterMap fun i =>
    match arr[i]! with
    | .text t =>
      let prev := if i = 0 then none else some arr[i - 1]!
      let next := if i + 1 < arr.size then some arr[i + 1]! else none
      let s := t.data
      let s := if !isExprTag prev && startsWs s then
          (match prev with
           | some (.text p) => if endsWs p.data then trimStartWs s else " " ++ trimStartWs s
           | _ => " " ++ trimStartWs s)
        else s
      let s := if !isExprTag next && endsWs s then trimEndWs s ++ " " else s
      if s = "" || (s = " " && removable) then none else some (withText (.text t) s)
    | n => some n
  out

/-- The namespace of an element (ElementNamespace, sec-elementnamespace, ns.svg-root-element),
    from the namespace of its fragment; and the namespace of its content (ChildNamespace,
    sec-childnamespace: ns.children-svg, ns.foreign-object, ns.children-mathml). -/
def elementNs (inherited : Ns) (name : String) : Ns :=
  if name == "svg" then .svg else if name == "math" then .mathml else inherited

/-- ChildNamespace (sec-childnamespace, ns.foreign-object). -/
def childNs (ns : Ns) (name : String) : Ns :=
  if ns == .svg && name == "foreignObject" then .html else ns

/-- A value as an attribute value of the model (sec-evaluateattributevalue). -/
def avalOf : AttrValue → AVal
  | .boolean => .bool
  | .expression e _ _ => .expr e
  | .chunks _ [] => .text ""
  | .chunks _ [.text _ data _] => .text data
  | .chunks _ [.expression e _] => .expr e
  | .chunks _ cs => .concat (cs.map fun c => match c with
    | .text _ data _ => .text data
    | .expression e _ => .expr e)

/-- The identifier fragment of a directive without a value (sec-class-directive-syntax, sec-style-directive-syntax). -/
def identJs (name : String) (sp : Span) : Js := { kind := .expression, span := sp, text := name }

/-- The static text of the `type` attribute of a start tag: `some (some t)` for static text,
    `some none` for a valueless attribute or an expression, `none` without one
    (bind.target.attribute-names). -/
def staticType (items : List AttrItem) : Option (Option String) :=
  items.findSome? fun it => match it with
    | .attribute a => if a.name == "type" then some (match avalOf a.value with
        | .text t => some t
        | _ => none) else none
    | _ => none

/-- ValidateBindTarget (sec-validatebindtarget) for the bindings of the model on an element
    named `el` (`svelte:element` for a dynamic element): `bind:value` is valid on `input` and
    `textarea` (bind.target.valid-elements; `select` is valid but outside the model), and
    `bind:checked` on an `input` whose `type` attribute is the static text `checkbox`
    (bind.target.checked-type). An `input` with `bind:value` and a dynamic, `number` or `range`
    type is outside the model (the conversions of sec-bind-value). Other bindings are rejected
    by `lowerAttrs`. -/
def checkBindings (el : String) (items : List AttrItem) : Except String Unit :=
  items.forM fun it => match it with
    | .directive d =>
      if d.kind == .bind && d.name == "value" then
        if el == "textarea" then pure ()
        else if el == "input" then match staticType items with
          | none => pure ()
          | some (some t) =>
            if t == "number" || t == "range" then throw s!"unsupported: bind:value on input type {t}"
            else pure ()
          | some none => throw "unsupported: bind:value on an input with a dynamic type"
        else if el == "select" then throw "unsupported: bind:value on select"
        else throw s!"bind_invalid_target: bind:value on {el}"
      else if d.kind == .bind && d.name == "checked" then
        if el == "input" && staticType items == some (some "checkbox") then pure ()
        else throw s!"bind_invalid_target: bind:checked on {el} without type=\"checkbox\""
      else pure ()
    | _ => pure ()

/-- The attributes and directives of an element (sec-attribute-runtime-client): `class`
    (converted with ToClassValue when its value is an unquoted expression, sec-class-attribute),
    `style`, event attributes (sec-event-attributes-syntax), other attributes, `class:` and
    `style:` directives, and the bindings `bind:value` and `bind:checked` as the attribute of
    their bound property (sec-annex-d-render-core). Transitions, animations, actions and
    attachments do not change the DOM that the model describes (Annex D.6) and are dropped;
    spread attributes, the other bindings, `on:` and `let:` are outside the model. -/
def lowerAttrs : List AttrItem → Except String (List RAttr)
  | [] => pure []
  | it :: rest => do
    let tail ← lowerAttrs rest
    match it with
    | .attribute a =>
      if a.name == "class" then
        pure (.classAttr (avalOf a.value) (match a.value with | .expression _ _ _ => true | _ => false) :: tail)
      else if a.name == "style" then pure (.styleAttr (avalOf a.value) :: tail)
      else if a.name.startsWith "on" && a.name.length > 2 && a.value.singleExpression?.isSome then
        match a.value.singleExpression? with
        | some e => pure (.event (a.name.drop 2).toString e :: tail)
        | none => pure tail
      else pure (.attr a.name (avalOf a.value) :: tail)
    | .directive d => match d.kind with
      | .class_ =>
        let e := (d.value.bind AttrValue.singleExpression?).getD (identJs d.name d.nameSpan)
        pure (.classDir d.name e :: tail)
      | .style =>
        let v := match d.value with
          | some v => avalOf v
          | none => .expr (identJs d.name d.nameSpan)
        pure (.styleDir d.name v (d.modifiers.contains "important") :: tail)
      | .transition | .in_ | .out | .animate | .use => pure tail
      | .bind =>
        -- the two-way bindings of the model (sec-annex-d-render-core): the bound property, written
        -- as the attribute `bind:value` or `bind:checked` (bind.value.property,
        -- bind.checked.initial); the shorthand `bind:value` binds the identifier `value`
        if d.name == "value" || d.name == "checked" then
          let e := (d.value.bind AttrValue.singleExpression?).getD (identJs d.name d.nameSpan)
          pure (.attr ("bind:" ++ d.name) (.expr e) :: tail)
        else throw s!"unsupported binding bind:{d.name}"
      | _ => throw s!"unsupported directive {d.name}"
    | .attach _ _ => pure tail
    | .spread _ _ => throw "unsupported: spread attributes"

/-- The attributes of `svelte:window`, `svelte:document` and `svelte:body` (svelte-window.event,
    svelte-window.class-directive-ignored): event attributes, as listeners; `class:` and `style:`
    directives, actions and attachments are dropped; bindings and other attributes are outside
    the model. -/
def lowerTargetAttrs : List AttrItem → Except String (List RAttr)
  | [] => pure []
  | it :: rest => do
    let tail ← lowerTargetAttrs rest
    match it with
    | .attribute a =>
      match a.value.singleExpression? with
      | some e =>
        if a.name.startsWith "on" && a.name.length > 2 then pure (.event (a.name.drop 2).toString e :: tail)
        else throw s!"unsupported attribute {a.name} on a special element"
      | none => throw s!"unsupported attribute {a.name} on a special element"
    | .directive d => match d.kind with
      | .class_ | .style | .use => pure tail
      | _ => throw s!"unsupported directive {d.name} on a special element"
    | .attach _ _ => pure tail
    | .spread _ _ => throw "unsupported: spread attributes"

/-- The state of lowering: the next snippet id and the snippet table (sec-annex-d-render-core). -/
structure LState where
  next : Nat := 0
  snippets : List (Nat × SnipDef) := []

/-- The monad of lowering (sec-annex-d-render-core). -/
abbrev LM := StateT LState (Except String)

/-- A fresh snippet id (sec-annex-d-render-core). -/
def alloc : LM Nat := do
  let s ← get
  set { s with next := s.next + 1 }
  pure s.next

/-- Add a snippet to the snippet table (sec-annex-d-render-core). -/
def register (sid : Nat) (d : SnipDef) : LM Unit :=
  modify fun s => { s with snippets := s.snippets ++ [(sid, d)] }

/-- The parameter list of a snippet block, `none` when it is empty (sec-snippet-block-syntax). -/
def paramsOf (js : Js) : Option Js := if js.text.trimAscii.toString = "" then none else some js

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

mutual
/-- Lower a fragment (sec-instantiatefragment step 1): white space processing, then the nodes. -/
def lowerFrag : Nat → Ns → Bool → Bool → List Node → LM (List RNode)
  | 0, _, _, _, _ => throw "lowering bound exhausted"
  | n + 1, ns, preserve, removable, nodes => do
    -- snippet blocks of the fragment, with their ids (snippet.scope.hoisting)
    let snips := nodes.filterMap fun nd => match nd with
      | .snippetBlock b => some b
      | _ => none
    let mut group : List (String × Nat) := []
    for b in snips do
      let sid ← alloc
      group := group ++ [(b.name.name, sid)]
    let decls ← lowerDecls n ns group nodes
    let specials ← lowerSpecials n nodes
    let inPlace := nodes.filter rendersInPlace
    let cleaned := if preserve then inPlace else cleanWs removable inPlace
    let body ← lowerRuns n ns preserve cleaned
    pure (decls ++ specials ++ body)

/-- `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head` (sec-svelte-window,
    sec-svelte-document, sec-svelte-body, sec-svelte-head): pseudo-elements named after them, which
    `stripL` removes from the DOM of the fragment (they are not in place,
    sec-cleanfragmentnodes step 1). The event attributes of the first three are their listeners
    (svelte-window.event, svelte-document.event, svelte-body.event); `class:` and `style:`
    directives, actions and attachments on them have no effect on the model
    (svelte-window.class-directive-ignored); their bindings are outside the model. The content of
    `svelte:head` is its children (svelte-head.client.insert). -/
def lowerSpecials : Nat → List Node → LM (List RNode)
  | 0, _ => throw "lowering bound exhausted"
  | _ + 1, [] => pure []
  | n + 1, nd :: rest => do
    let tail ← lowerSpecials n rest
    match nd with
    | .element e => match e.form with
      | .special .window => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:window" a [] :: tail)
      | .special .document => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:document" a [] :: tail)
      | .special .body => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:body" a [] :: tail)
      | .special .head => do
        let kids ← lowerFrag n .html false false e.children
        pure (.element .html "svelte:head" [] kids :: tail)
      | _ => pure tail
    | _ => pure tail

/-- Const tags and snippet blocks (they render nothing and bind names in the fragment) (sec-annex-d-render-core). -/
def lowerDecls : Nat → Ns → List (String × Nat) → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, ns, group, nd :: rest => do
    let tail ← lowerDecls n ns group rest
    match nd with
    | .constTag t => pure (.constTag t.pattern t.init :: tail)
    | .snippetBlock b =>
      let sid := (group.lookup b.name.name).getD 0
      let body ← lowerFrag n ns false false b.body
      register sid { params := paramsOf b.parameters, body := body, group := group }
      pure (.snippet b.name.name sid :: tail)
    | _ => pure tail

/-- Text runs (sec-expression-tag-runtime) and the other nodes, in order. -/
def lowerRuns : Nat → Ns → Bool → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, ns, preserve, nodes@(nd :: rest) =>
    match nd with
    | .text _ | .expressionTag _ =>
      let run := nodes.takeWhile (fun x => match x with | .text _ | .expressionTag _ => true | _ => false)
      let after := nodes.drop run.length
      let parts := run.filterMap fun x => match x with
        | .text t => some (TPart.text t.data)
        | .expressionTag t => some (TPart.expr t.expr)
        | _ => none
      do
        let tail ← lowerRuns n ns preserve after
        pure (.text parts :: tail)
    | _ => do
      let r ← lowerNode n ns preserve nd
      let tail ← lowerRuns n ns preserve rest
      pure (r ++ tail)

/-- One node that renders in place (sec-annex-d-render-core). -/
def lowerNode : Nat → Ns → Bool → Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, ns, preserve, nd =>
    match nd with
    | .htmlTag t => pure [.html t.expr]
    | .renderTag t => match renderCall t.expr with
      | some (f, args, opt) => pure [.render f args opt]
      | none => throw s!"unsupported render tag {t.expr.text}"
    | .ifBlock b => do
      let alt ← match b.alternate with
        | some a => lowerFrag n ns preserve false a
        | none => pure []
      let r ← b.branches.foldrM (fun br acc => do
        let body ← lowerFrag n ns preserve false br.body
        pure [RNode.ifb br.test body acc]) alt
      pure r
    | .eachBlock b => do
      let body ← lowerFrag n ns preserve false b.body
      let fb ← match b.fallback with
        | some f => lowerFrag n ns preserve false f
        | none => pure []
      pure [.each b.expression b.context (b.index.map (·.name)) b.key body fb]
    | .keyBlock b => do
      let body ← lowerFrag n ns preserve false b.body
      pure [.key b.expression body]
    | .awaitBlock b => do
      let pend ← match b.pending with
        | some p => lowerFrag n ns preserve false p
        | none => pure []
      let (tp, tb) ← match b.thenClause with
        | some c => do pure (c.pattern, ← lowerFrag n ns preserve false c.body)
        | none => pure (none, [])
      let (cp, cb, hasCatch) ← match b.catchClause with
        | some c => do pure (c.pattern, ← lowerFrag n ns preserve false c.body, true)
        | none => pure (none, [], false)
      pure [.await b.expression pend tp tb cp cb hasCatch]
    | .element e => match e.form with
      | .regular => do
        let ens := elementNs ns e.name
        let tag := if ens == .html then e.name.toLower else e.name
        checkBindings e.name e.attributes
        let attrs ← lowerAttrs e.attributes
        let pre := preserve || e.name == "pre" || e.name == "textarea"
        let removable := ["select", "datalist", "table", "tbody", "thead", "tfoot", "tr",
          "colgroup"].contains e.name || (childNs ens e.name == .svg && e.name != "text")
        let kids ← lowerFrag n (childNs ens e.name) pre removable e.children
        pure [.element ens tag attrs kids]
      | .component => do
        if !comps.contains e.name then throw s!"unknown component {e.name}"
        -- bind:, on: and let: on a component are outside the model (Annex D.6); the other
        -- directives are compile errors on components (sec-component-elements). An attachment
        -- is passed as a Symbol-keyed prop, which a component without rest props never reads.
        let props ← e.attributes.filterMapM fun a => match a with
          | .attribute a => pure (some (a.name, avalOf a.value))
          | .directive d => throw s!"unsupported: directive {d.name} on a component"
          | .attach _ _ => pure none
          | .spread _ _ => throw "unsupported: spread props"
        let snips := e.children.filterMap fun nd => match nd with
          | .snippetBlock b => some b
          | _ => none
        let mut group : List (String × Nat) := []
        for b in snips do
          let sid ← alloc
          group := group ++ [(b.name.name, sid)]
        let _ ← lowerDecls n ns group e.children
        let rest := e.children.filter (fun nd => match nd with | .snippetBlock _ => false | _ => true)
        let restNodes := (rest.filter rendersInPlace).filter (fun nd => match nd with
          | .text t => !allWs t.data
          | _ => true)
        let children ← if restNodes.isEmpty then pure group else do
          let sid ← alloc
          let body ← lowerFrag n ns preserve false rest
          register sid { params := none, body := body, group := group }
          pure (group ++ [("children", sid)])
        pure [.comp e.name props children]
      | .special .element => do
        let tagE ← match e.attributes.findSome? (fun a => match a with
            | .attribute a => if a.name == "this" then a.value.singleExpression? else none
            | _ => none) with
          | some t => pure t
          | none => throw "svelte:element: the tag must be an expression"
        -- the static namespace (SvelteElementNamespace, sec-svelteelementnamespace): a text
        -- `xmlns` attribute (step 1), else the namespace of the enclosing fragment (step 2,
        -- approximated as for regular elements); an `xmlns` expression (step 1 of
        -- sec-elementcreationnamespace) is outside the model
        let xmlns := e.attributes.findSome? (fun a => match a with
          | .attribute a => if a.name == "xmlns" then some a.value else none
          | _ => none)
        let sns ← match xmlns with
          | none => pure ns
          | some v => match avalOf v with
            | .text t => pure (if t == "http://www.w3.org/2000/svg" then Ns.svg
                else if t == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
            | _ => throw "unsupported: an xmlns expression on svelte:element"
        checkBindings "svelte:element" e.attributes
        let attrs ← lowerAttrs (e.attributes.filter (fun a => match a with
          | .attribute a => a.name != "this"
          | _ => true))
        -- the content's namespace follows the static namespace (sec-svelte-element-namespace)
        let kids ← lowerFrag n sns preserve false e.children
        pure [.dynamic sns tagE attrs kids]
      | .special .boundary => do
        if !e.attributes.isEmpty then throw "unsupported: attributes of svelte:boundary"
        let snips := e.children.filterMap fun nd => match nd with
          | .snippetBlock b => some b
          | _ => none
        let mut group : List (String × Nat) := []
        for b in snips do
          let sid ← alloc
          group := group ++ [(b.name.name, sid)]
        let _ ← lowerDecls n ns group e.children
        let rest := e.children.filter (fun nd => match nd with
          | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
          | _ => true)
        let kids ← lowerFrag n ns preserve false rest
        pure [.boundary (group.lookup "failed") kids]
      | _ => throw s!"unsupported element {e.name}"
    | _ => throw "unsupported node"
end

end

/-- Lower the template of a component (sec-instantiatefragment) to the core language. -/
def lowerComponent (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
    (fragment : List Node) : LM (List RNode) :=
  lowerFrag comps renderCall (100000) .html false false fragment

end SvelteRender.Lower
