/-
  Annex D.6 (SvelteRender): text runs, attribute values, and the state of an element computed from
  its attributes and directives. These functions are shared by the denotational semantics
  (`render`) and the operational semantics (`mount`, `update`): both compute an element's state
  from the current scope in the same way. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Basic

namespace SvelteRender

open SvelteCore

variable {V : Type} (C : RCtx V)

/-- EvaluateTextRun(run) (sec-evaluatetextrun, markup.expression-tag.stringify,
    markup.expression-tag.nullish): the decoded texts and the stringified expression values, in
    order. Also the value of an attribute with several chunks (sec-evaluateattributevalue step 4,
    attr.eval.concatenation). -/
def textRun (sc : Scope V) : List TPart → R V String
  | [] => pure ""
  | .text s :: ps => do
    let rest ← textRun sc ps
    pure (s ++ rest)
  | .expr e :: ps => do
    let v ← C.eval sc e
    let s ← C.text v
    let rest ← textRun sc ps
    pure (s ++ rest)

/-- EvaluateAttributeValue(value) (sec-evaluateattributevalue, attr.eval.single-expression,
    attr.eval.text): `true` without a value, the decoded text, the value of a single expression
    without conversion, or the concatenation. Also the value of a component prop
    (component.props.attribute-value). -/
def attrValue (sc : Scope V) : AVal → R V V
  | .bool => pure C.true_
  | .text s => pure (C.ofString s)
  | .expr e => C.eval sc e
  | .concat ps => do
    let s ← textRun C sc ps
    pure (C.ofString s)

/-- Whether ApplyAttribute sets an attribute of this name with setAttribute for a value that is not
    a String (steps 13 and 14 of sec-applyattribute): `data-` and `aria-` attributes have no
    property setter on any element. For other names the result depends on the property setters of
    the element's prototype chain, which the model does not describe. -/
def plainAttrName (name : String) : Bool :=
  name.startsWith "data-" || name.startsWith "aria-"

/-- The bound property of a two-way binding of the model (sec-annex-d-render-core), written as a
    String: for `bind:checked`, ToBoolean of the bound value (bind.checked.initial), as `true` or
    `false`; for `bind:value`, the empty String when the bound value is nullish and otherwise the
    String that the `value` property holds after it is set to the value (bind.value.initial,
    bind.value.property). -/
def bindString (name : String) (v : V) : R V (Option String) :=
  if name == "bind:checked" then pure (some (if C.truthy v then "true" else "false"))
  else if C.nullish v then pure (some "")
  else match C.string? v with
    | some s => pure (some s)
    | none => do
      let s ← C.text v
      pure (some s)

/-- The content attribute that ApplyAttribute (sec-applyattribute) leaves for an attribute that is
    not `class`, `style` or an event attribute, whose value is the JavaScript value `v`
    (attr.runtime.nullish-removed, attr.runtime.stringified; for `svelte:element`, steps 5.k-5.m
    of sec-applyspreadattributes): `none` when the value is nullish, the String itself, or
    ToString of the value for a name without a property setter. A non-String value of another
    name is outside the model. The names `bind:value` and `bind:checked` are the bound
    properties of the two-way bindings of the model (`bindString`). -/
def attrStringV (name : String) (v : V) : R V (Option String) :=
  if name.startsWith "bind:" then bindString C name v
  else if C.nullish v then pure none
  else match C.string? v with
    | some s => pure (some s)
    | none =>
      if plainAttrName name then do
        let s ← C.text v
        pure (some s)
      else throw (.model s!"attribute '{name}' with a value that is not a String")

/-- The content attribute that ApplyAttribute (sec-applyattribute) leaves for an attribute of a
    regular element that is not `class`, `style` or an event attribute (attr.runtime.static,
    attr.runtime.nullish-removed, attr.runtime.stringified): the empty String without a value,
    the text, `attrStringV` for a single expression, the concatenation of several chunks. -/
def attrString (sc : Scope V) (name : String) : AVal → R V (Option String)
  | .bool => pure (some "")
  | .text s => pure (some s)
  | .expr e => do
    let v ← C.eval sc e
    attrStringV C name v
  | .concat ps => do
    let s ← textRun C sc ps
    pure (some s)

/-- The computed class String of a `class` attribute (sec-class-attribute, sec-toclassattribute):
    `class` without a value gives the empty attribute and a static empty value gives none
    (attr.class.static-empty); an expression value is converted with ToClassValue when `clsx`
    (attr.class.object, attr.class.array) and with ToClassAttribute (attr.class.nullish,
    attr.class.quoted-expression); several chunks are concatenated. -/
def classBase (sc : Scope V) (clsx : Bool) : AVal → R V (Option String)
  | .bool => pure (some "")
  | .text s => pure (if s = "" then none else some s)
  | .expr e => do
    let v ← C.eval sc e
    C.classOf clsx v
  | .concat ps => do
    let s ← textRun C sc ps
    pure (if s = "" then none else some s)

/-- The value of a `style` attribute whose value is the JavaScript value `v` (sec-style-attribute,
    attr.style.string, attr.style.nullish): none for a nullish value, otherwise the value
    converted to a String. -/
def styleBaseV (v : V) : R V (Option String) :=
  if C.nullish v then pure none
  else do
    let s ← C.text v
    pure (some s)

/-- The value of a `style` attribute of a regular element (sec-style-attribute,
    attr.style.string, attr.style.nullish). -/
def styleBase (sc : Scope V) : AVal → R V (Option String)
  | .bool => pure (some "")
  | .text s => pure (some s)
  | .expr e => do
    let v ← C.eval sc e
    styleBaseV C v
  | .concat ps => do
    let s ← textRun C sc ps
    pure (some s)

/-- What the attributes and directives of an element contribute, collected in source order
    (sec-attribute-runtime-client). `classBase` is the class of the `class` attribute when the
    element has no `class:` directive, `classDirBase` the base of ClassTokenSet when it has
    some (sec-classtokenset); they differ only for a `class` attribute without a value, which
    gives an empty class attribute on its own (attr.class.static-empty) and the base
    ToClassAttribute(ToClassValue(true)) = "true" with directives. -/
structure AttrAcc (V : Type) where
  attrs : List (String × String) := []
  classBase : Option (Option String) := none
  classDirBase : Option (Option String) := none
  classDirs : List (String × Bool) := []
  styleBase : Option (Option String) := none
  styleDirs : List (String × Option String × Bool) := []
  listeners : List (String × V) := []

/-- One item of a start tag (sec-attribute-runtime-client): an attribute is applied with
    ApplyAttribute (sec-applyattribute); a `class:` directive contributes its condition
    (class.truthy); a `style:` directive its value, absent when nullish or empty (style.absent);
    an event attribute its handler, unless the handler is nullish (sec-event-attributes,
    event.handler.nullish).

    When `spread` is true, the attributes are applied as for an element with a spread attribute,
    as CreateDynamicElement does for `svelte:element` (sec-createdynamicelement step 3,
    sec-applyspreadattributes): the value of every attribute is first evaluated with
    EvaluateAttributeValue (step 2.b, so an attribute without a value is `true`), a `class`
    value is converted with ToClassValue (step 4, also for a quoted value), and the other
    attributes are applied by steps 5.k-5.m (`attrStringV`). -/
def attrStep (spread : Bool) (sc : Scope V) (acc : AttrAcc V) : RAttr → R V (AttrAcc V)
  | .attr name v => do
    let s ← if spread then do
        let w ← attrValue C sc v
        attrStringV C name w
      else attrString C sc name v
    match s with
    | some s => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) ++ [(name, s)] }
    | none => pure { acc with attrs := acc.attrs.filter (fun p => p.1 != name) }
  | .classAttr v clsx => do
    let b ← if spread then do
        let w ← attrValue C sc v
        C.classOf true w
      else classBase C sc clsx v
    let bd ← match spread, v with
      | false, .bool => C.classOf true C.true_
      | _, _ => pure b
    pure { acc with classBase := some b, classDirBase := some bd }
  | .styleAttr v => do
    let b ← if spread then do
        let w ← attrValue C sc v
        styleBaseV C w
      else styleBase C sc v
    pure { acc with styleBase := some b }
  | .classDir name e => do
    let v ← C.eval sc e
    pure { acc with classDirs := acc.classDirs ++ [(name, C.truthy v)] }
  | .styleDir name a imp => do
    let v ← attrValue C sc a
    if C.nullish v then pure { acc with styleDirs := acc.styleDirs ++ [(name, none, imp)] }
    else do
      let s ← C.text v
      pure { acc with styleDirs := acc.styleDirs ++ [(name, if s = "" then none else some s, imp)] }
  | .event type e => do
    -- event.handler.nullish: a nullish handler adds no listener, so a dispatch runs nothing for it
    let v ← C.eval sc e
    if C.nullish v then pure acc
    else pure { acc with listeners := acc.listeners ++ [(type, v)] }

/-- ASCII white space (sec-classtokenset: the tokens of base split on ASCII white space). -/
def isAsciiWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

/-- The maximal runs of characters of a list that do not satisfy `sep` (sec-classtokenset). -/
def splitChars (sep : Char → Bool) : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: cs, cur =>
    if sep c then String.ofList cur.reverse :: splitChars sep cs [] else splitChars sep cs (c :: cur)

/-- The ordered set of tokens of a class String (sec-classtokenset). -/
def classTokens (s : String) : List String :=
  ((splitChars isAsciiWs s.toList []).filter (· ≠ "")).foldl
    (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-- ClassTokenSet(base, directives) (sec-classtokenset; class.set, class.precedence,
    class.no-attribute): the tokens of the class attribute, then each directive adds or removes
    its class name. Without directives the attribute is kept as computed (`base`); with
    directives (base `dirBase`), an empty set means no `class` attribute. -/
def classState (base dirBase : Option (Option String)) (dirs : List (String × Bool)) :
    Option (List String) :=
  match dirs with
  | [] => match base with
    | some (some s) => some (classTokens s)
    | _ => none
  | _ =>
    let start := match dirBase with
      | some (some s) => classTokens s
      | _ => []
    let toks := dirs.foldl (fun t (n, on) =>
      if on then (if t.contains n then t else t ++ [n]) else t.filter (· != n)) start
    if toks.isEmpty then none else some toks

/-- The property name of a CSS declaration, ASCII-lowercased unless it is a custom property
    (sec-styledeclarations step 3.a, style.name.case, style.custom-property). -/
def cssName (n : String) : String :=
  let n := n.trimAscii.toString
  if n.startsWith "--" then n else n.toLower

/-- The declarations of a CSS declaration list (sec-styledeclarations step 3): property, value and
    whether it has the `!important` priority. The model splits at `;` and at the first `:` and
    does not handle comments, quotes or parentheses (Annex D.6 simplifications). -/
def parseDecls (s : String) : List (String × String × Bool) :=
  (s.splitOn ";").filterMap fun d =>
    match d.splitOn ":" with
    | [] | [_] => none
    | n :: rest =>
      let v := (":".intercalate rest).trimAscii.toString
      let name := cssName n
      if name = "" then none
      else if v.endsWith "!important" then
        some (name, (v.dropEnd 10).trimAscii.toString, true)
      else some (name, v, false)

/-- StyleDeclarations(base, directives) (sec-styledeclarations; style.set, style.absent,
    style.important, style.precedence, style.no-attribute): the declarations of the `style`
    attribute whose property no directive names, then the directives without and with
    `important` whose value is not absent. Without directives the attribute is kept as computed;
    with directives, an empty list means no `style` attribute. -/
def styleState (base : Option (Option String)) (dirs : List (String × Option String × Bool)) :
    Option (List (String × String × Bool)) :=
  match dirs with
  | [] => match base with
    | some (some s) => some (parseDecls s)
    | _ => none
  | _ =>
    let reserved := dirs.map (fun d => cssName d.1)
    let fromBase := match base with
      | some (some s) => (parseDecls s).filter (fun d => !reserved.contains d.1)
      | _ => []
    let dir (imp : Bool) := dirs.filterMap fun (n, v, i) =>
      if i == imp then v.map (fun v => (cssName n, v, imp)) else none
    let decls := fromBase ++ dir false ++ dir true
    if decls.isEmpty then none else some decls

/-- The state of an element after its attributes and directives are applied
    (sec-attribute-runtime-client, sec-class-directive-runtime, sec-style-directive-runtime). The
    same function gives the state after an update (attr.runtime.update, attr.class.update,
    class.update, style.update): an update re-applies the changed values, and the resulting
    state is the one computed from the current values. `spread` selects the rules of an element
    with a spread attribute (`attrStep`), which `svelte:element` uses
    (sec-createdynamicelement step 3). -/
def attrsOf (spread : Bool) (sc : Scope V) (as : List RAttr) : R V (EData V) := do
  let acc ← as.foldlM (attrStep C spread sc) {}
  pure { attrs := acc.attrs, classes := classState acc.classBase acc.classDirBase acc.classDirs,
         style := styleState acc.styleBase acc.styleDirs, listeners := acc.listeners }

/-- `mapM` in the result monad, written out so that its unfolding is under the model's control (sec-annex-d-render-semantics). -/
def mapR {α β : Type} (f : α → R V β) : List α → R V (List β)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← mapR f as
    pure (b :: bs)

/-! ## Scopes of fragments, items, snippets and components -/

/-- The bindings of the snippet blocks of a fragment, which are visible in the whole fragment
    (snippet.scope.hoisting), each closing over `sc` (snippet.scope.closure). -/
def snippetBinds (sc : Scope V) : List RNode → Scope V
  | [] => []
  | .snippet n sid :: ns => (n, .snip sid sc) :: snippetBinds sc ns
  | _ :: ns => snippetBinds sc ns

/-- Values as bindings (sec-template-declarations). -/
def valBinds (bs : List (String × V)) : Scope V := bs.map (fun (n, v) => (n, Bind.val v))

/-- EvaluateConstTags (sec-const-tag; const.value, const.before-use): the const tags of a fragment
    in source order, each destructuring the value of its initializer. -/
def constBinds (sc : Scope V) : List RNode → R V (Scope V)
  | [] => pure sc
  | .constTag pat init :: ns => do
    let v ← C.eval sc init
    let bs ← C.bind sc pat v
    constBinds (valBinds bs ++ sc) ns
  | _ :: ns => constBinds sc ns

/-- The scope of the nodes of a fragment: the enclosing scope with the bindings of its const tags
    and snippet blocks (sec-scopes-runtime). -/
def fragScope (sc : Scope V) (ns : List RNode) : R V (Scope V) := do
  let sc1 ← constBinds C sc ns
  pure (snippetBinds sc1 ns ++ sc1)

/-- The scope of an each item (sec-createeachblock step 3.d.vi.2): the context pattern bound to
    the element and the index bound to its position (each.render, each.no-context). -/
def itemScope (sc : Scope V) (ctx : Option Js) (idx : Option String) (x : V) (i : Nat) :
    R V (Scope V) := do
  let bs ← match ctx with
    | none => pure []
    | some p => C.bind sc p x
  let ib : Scope V := match idx with
    | none => []
    | some n => [(n, .val (C.index i))]
  pure (valBinds bs ++ ib ++ sc)

/-- The elements of a list with their positions: the index of each element of an each block
    (sec-createeachblock step 3.d, each.render, each.keyed.index). -/
def indexed {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | x :: xs, i => (x, i) :: indexed xs (i + 1)

/-- EachItemKey for a keyed block (sec-eachitemkey): the key expression in each item's scope.
    An unkeyed block has no keys to compare (its items are matched by position). -/
def eachKeys (key : Option Js) (scs : List (Scope V)) : R V (List V) :=
  match key with
  | none => pure []
  | some k => mapR (fun s => C.eval s k) scs

/-- Whether a list of keys contains two keys at different positions that are SameValueZero
    (sec-createeachblock step 3.e, each.key.duplicate). -/
def hasDup (eq : V → V → Bool) : List V → Bool
  | [] => false
  | k :: ks => ks.any (eq k) || hasDup eq ks

/-- The scope of the body of snippet `d` closing over `clo`, called with the argument values `vs`
    (sec-rendersnippet; snippet.params.values, snippet.scope.recursion). -/
def snippetScope (clo : Scope V) (d : SnipDef) (vs : List V) : R V (Scope V) := do
  let clo' := d.group.map (fun (n, s) => (n, Bind.snip s clo)) ++ clo
  let bs ← match d.params with
    | none => pure []
    | some ps => C.bindParams clo' ps vs
  pure (valBinds bs ++ clo')

/-- The scope of the template of component `d` (sec-component-instantiation, sec-props-rune): each
    declared prop is the value of the attribute of that name (props.read.value), or the snippet
    prop of that name (component.props.snippets, component.props.children) closing over the
    parent's scope; when the attribute is absent or its value is undefined, the prop is the value
    of its fallback expression (props.fallback.undefined), or undefined without one. -/
def propScope (sc : Scope V) (d : CompDef) (vals : List (String × V))
    (snips : List (String × Nat)) : R V (Scope V) :=
  d.props.mapM fun (n, dflt) =>
    let fallback : R V (String × Bind V) := match dflt with
      | some e => do
        let v ← C.eval [] e
        pure (n, Bind.val v)
      | none => pure (n, Bind.val C.undefined)
    match vals.lookup n with
    | some v => if C.isUndefined v then fallback else pure (n, Bind.val v)
    | none => match snips.lookup n with
      | some sid => pure (n, Bind.snip sid sc)
      | none => fallback

/-- The tag name of an element created by `svelte:element` (sec-createdynamicelement step 2,
    svelte-element.create): lowercased in the HTML namespace, as by `document.createElement`. -/
def normTag (ns : Ns) (t : String) : String := if ns == .html then t.toLower else t

/-- ElementCreationNamespace(element, tag) (sec-elementcreationnamespace steps 2-5) for a
    `svelte:element` whose static namespace (SvelteElementNamespace, sec-svelteelementnamespace,
    computed by lowering) is `ns`: SVG when `ns` is SVG or the tag is `svg`
    (svelte-element.ns.svg-tag), MathML when `ns` is MathML, HTML otherwise. Step 1 (an `xmlns`
    attribute whose value is an expression) is outside the model. -/
def creationNs (ns : Ns) (t : String) : Ns :=
  if ns == .svg || t == "svg" then .svg else if ns == .mathml then .mathml else .html

end SvelteRender
