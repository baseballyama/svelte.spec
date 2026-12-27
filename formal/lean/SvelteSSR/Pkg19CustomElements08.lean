/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": components with `slot` elements, compiled with
  and without the custom element option, as ordinary and as hosted instances; spread attributes on
  custom elements on the server; and the data of custom elements during hydration.

  `Server.lean` and `Hydrate.lean` have neither slot elements nor the custom element option, and there a
  custom element is an ordinary element. The language of this file (`Node`) adds, to texts, elements and
  blocks:

  * `slot` elements with slot props and fallback content, `$$slots`, and component elements with slot
    content, `let:` directives and snippet blocks (sec-legacy-slots, sec-slot-attribute);
  * spread attributes.

  A component is compiled (`compile`) with or without the custom element option. The option changes the
  module: the names that a rest element of `$props()` leaves out, and the style sheets that the module
  adds. The code of a slot element is the same: it looks at the `$$host` entry of the props of its
  instance when it runs on the client (`node`, sec-instantiatehostedslot), so whether it creates a
  native `slot` element is a property of the instance and not of the module. `start` with a host is what
  the element class does (sec-host-connected), without one what `mount`, `hydrate` and `render` do.

  An instance (`Out`) keeps, for a custom element, the attributes that the client applies with
  SetCustomElementData (sec-setcustomelementdata) with their values. The client creates its DOM
  (`fresh`), or hydrates server-rendered nodes with it (`claim`), whatever these are; both perform the
  calls and record them in a trace.

  The theorems are in `Pkg19CustomElements08Slots.lean`, `Pkg19CustomElements08Names.lean` and
  `Pkg19CustomElements08Data.lean`, the executable in `Pkg19CustomElements08Command.lean`.
-/
import SvelteSSR.SsrIntRoot
import SvelteSSR.SsrIntAttrs
import SvelteSSR.Pkg11Bindings04
import SvelteLegacy.Slots

namespace SvelteSSR.Pkg19CustomElements08

open SvelteCore SvelteRender SvelteSSR SvelteElements SvelteElements.CE.Full
open SvelteLegacy (SlotChild SlotOutcome renderSlot)

/-! ## The language -/

/-- An item of a start tag: an attribute or directive of the core language, or a spread attribute. -/
inductive Item where
  | plain (a : RAttr)
  | spread (e : Js)
deriving Repr, BEq, Inhabited

/-- A node of a template.

* `ifSlot name a b` is `{#if $$slots.name}a{:else}b{/if}` (sec-legacy-dollar-slots);
* `slot name props fallback`: a slot element; its name is `"default"` without a `name` attribute
  (sec-slot-element);
* `comp name props groups snips`: a component element. A group is slot content (sec-slot-attribute): the
  text of the `slot` attribute (none for the default content), its `let:` directives (property and
  variable) and its nodes. `snips` are the snippet blocks among the children: name, parameter, body. -/
inductive Node where
  | text (parts : List TPart)
  | el (ns : Ns) (tag : String) (items : List Item) (kids : List Node)
  | ifb (test : Js) (cons alt : List Node)
  | ifSlot (name : String) (cons alt : List Node)
  | each (coll : Js) (var : String) (body : List Node)
  | slot (name : String) (props : List (String × AVal)) (fallback : List Node)
  | comp (name : String) (props : List (String × AVal))
      (groups : List (Option String × List (String × String) × List Node))
      (snips : List (String × Option String × List Node))
deriving Inhabited

/-- Slot content of a component element. -/
abbrev Group := Option String × List (String × String) × List Node
/-- A snippet block among the children of a component element. -/
abbrev Snip := String × Option String × List Node

/-- A component: the props that it declares with their fallback expressions, the variable of the rest
    element of `$props()`, its style sheet, and its template. -/
structure Comp where
  props : List (String × Option Js) := []
  rest : Option String := none
  css : Option String := none
  body : List Node
deriving Inhabited

/-- The components of a program, by name. -/
abbrev App := List (String × Comp)

/-- Which components are custom element components (sec-custom-element-compilation): the compile option,
    or the `customElement` attribute of `svelte:options`. -/
abbrev Opts := String → Bool

/-! ## Compilation -/

/-- A key of the props record of an instance: a prop of the user, or `$$host` (sec-host-connected
    step 11). Prop names that start with `$$` are reserved, so they are not keys of the user. -/
inductive Key where
  | user (n : String)
  | host
deriving DecidableEq, Repr

/-- The client and the server module of a component. `excl`: the keys that the rest element of
    `$props()` leaves out; `clientStyle`, `serverStyle`: the style sheet that an instance adds to the
    document (or shadow root), and to the `head` of a render. -/
structure Module where
  props : List (String × Option Js)
  rest : Option String
  excl : List Key
  clientStyle : Option String
  serverStyle : Option String
  body : List Node

/-- Compilation of a component, with the `css` option `"injected"` or not, as a custom element component
    or not: a custom element component leaves `$$host` out of the rest props, injects
    its styles on the client whatever the `css` option (ce.compile.css-injected) and never on the server
    (ce.server.no-css). -/
def compile (injected ce : Bool) (c : Comp) : Module where
  props := c.props
  rest := c.rest
  excl := c.props.map (fun p => .user p.1) ++ (if ce then [.host] else [])
  clientStyle := if injected || ce then c.css else none
  serverStyle := if injected && !ce then c.css else none
  body := c.body

/-- The module of the component named `name`. -/
def App.mod (A : App) (injected : Bool) (o : Opts) (name : String) : Option Module :=
  (A.lookup name).map (compile injected (o name))

/-! ## Values and environments -/

/-- What this file needs of JavaScript besides `SCtx`: the own enumerable String-keyed properties of a
    value in order (none for undefined and null), IsCallable, an object with the given properties, the
    host object, and `typeof` and ToString for SetCustomElementData. -/
structure XCtx (V : Type) extends SCtx V where
  props : V → R V (List (String × V))
  isFn : V → Bool
  mkObj : List (String × V) → V
  hostV : V
  data : DOracle V

/-- A host with an instance (sec-custom-element-lifecycle): whether it has a shadow root. -/
structure Host where
  shadow : Bool
deriving DecidableEq, Repr

mutual
/-- The environment of a template: the values of its variables, the slot map of its instance
    (sec-slot-element-runtime) and the `$$host` entry of the props of its instance. -/
inductive Env (V : Type) where
  | mk (sc : Scope V) (slots : List (String × Fill V)) (host : Option Host)
/-- An entry of a slot map: slot content or a snippet block, with the environment of the component that
    passes it. -/
inductive Fill (V : Type) where
  | content (lets : List (String × String)) (body : List Node) (env : Env V)
  | snippet (param : Option String) (body : List Node) (env : Env V)
end

variable {V : Type}

/-- The variables of an environment. -/
def Env.sc : Env V → Scope V
  | .mk sc _ _ => sc
/-- The slot map of an environment. -/
def Env.slots : Env V → List (String × Fill V)
  | .mk _ s _ => s
/-- The host of an environment. -/
def Env.host : Env V → Option Host
  | .mk _ _ h => h
/-- The environment with more variables. -/
def Env.push (bs : List (String × V)) : Env V → Env V
  | .mk sc s h => .mk (valBinds bs ++ sc) s h

/-- `$$props.$$host?.$$shadowRoot`: the instance is hosted by an element with a shadow root. -/
def Env.native (E : Env V) : Bool := (E.host.map (·.shadow)).getD false

/-- The target of the compilation. -/
inductive Side where
  | client
  | server
deriving DecidableEq, Repr

/-! ## Start tags -/

/-- The attributes of a custom element that the client applies: with SetCustomElementData in source
    order, or, when the start tag has a spread attribute (`spread`), the merged object. -/
structure CeData (V : Type) where
  key : String
  spread : Bool
  calls : List (String × V)

/-- An element after its start tag is evaluated: attributes, classes, styles and listeners as in
    `SvelteRender`, and the data of a custom element. -/
structure Tag (V : Type) where
  d : EData V
  ce : Option (CeData V) := none

/-- Whether the start tag has an attribute named `is` (sec-custom-element-data). -/
def hasIs (items : List Item) : Bool :=
  items.any fun i => match i with
    | .plain (.attr n _) => n == "is"
    | _ => false

/-- A custom element (sec-custom-element-data): a regular element of the HTML namespace whose name
    contains `-` or that has an `is` attribute. -/
def isCE (ns : Ns) (tag : String) (items : List Item) : Bool :=
  isHtml ns && (tag.contains '-' || hasIs items)

/-- The `is` attribute when it is static text. -/
def isText (items : List Item) : Option String :=
  items.findSome? fun i => match i with
    | .plain (.attr "is" (.text s)) => some s
    | _ => none

/-- Whether an item is a spread attribute. -/
def Item.isSpread : Item → Bool
  | .spread _ => true
  | _ => false

/-- The name under which the server writes a property of a spread attribute (attr.server.serialize,
    ce.data.server-spread-case): as it is in SVG, in MathML and on a custom element, and otherwise
    with ASCII letters in lower case (what becomes of other letters is implementation-defined). -/
def spreadName (ns : Ns) (ce : Bool) (k : String) : String :=
  if isHtml ns && !ce then k.toLower else k

section tags
variable (S : XCtx V)

/-- `class`, `style`, directives and event attributes, as `attrStep`; other attributes are not
    collected here. -/
def restItem (spread : Bool) (sc : Scope V) (acc : AttrAcc V) : Item → R V (AttrAcc V)
  | .plain (.attr _ _) => pure acc
  | .plain a => attrStep S.srv spread sc acc a
  | .spread e => do
    let o ← S.eval sc e
    let ps ← S.props o
    ps.foldlM (fun acc p =>
      if p.1 = "class" then do
        let b ← S.classOf true p.2
        pure { acc with classBase := some b, classDirBase := some b }
      else if p.1 = "style" then do
        let b ← styleBaseV S.srv p.2
        pure { acc with styleBase := some b }
      else pure acc) acc

/-- Whether the server writes an attribute for an entry of the merged object of a start tag with a spread
    attribute (attr.server.spread): not a function, and not a name that is omitted. -/
def kept (p : String × V) : Bool := !S.isFn p.2 && !Pkg11Bindings04.skipName p.1

/-- The entries that an item adds to the merged object of a start tag with a spread attribute, on the
    server: an attribute of the source under its name in lower case (in HTML), a property of a spread
    attribute under its key. `class` and `style` are collected by `restItem`. -/
def srvEntries (ns : Ns) (sc : Scope V) : Item → R V (List (String × V))
  | .plain (.attr n v) => do
    let w ← attrValue S.srv sc v
    pure [(srvName ns n, w)]
  | .plain _ => pure []
  | .spread e => do
    let o ← S.eval sc e
    let ps ← S.props o
    pure (ps.filter fun p => p.1 != "class" && p.1 != "style")

/-- The attributes that an item writes on the server in a start tag without a spread attribute: names and
    SerializeAttribute of the values (none: omitted). An attribute without a value has the empty String,
    also where the client has `"true"` (the note of sec-custom-element-data-server). -/
def srvWrites (ns : Ns) (tag : String) (ce : Bool) (sc : Scope V) :
    Item → R V (List (String × Option String))
  | .plain (.attr n .bool) => pure [(srvName ns n, some "")]
  | .plain (.attr n v) => do
    let o ← srvAttrVal S.toSCtx ns tag ce sc n v
    pure [(srvName ns n, o)]
  | _ => pure []

/-- The merged object of entries: one for each key, with the last value. Its order (the position of the last
    entry, where an object of ECMAScript has that of the first) is the order of the attributes in the
    output, which is implementation-defined. -/
def mergeAll (l : List (String × V)) : List (String × V) :=
  l.foldl (fun acc p => acc.filter (fun q => q.1 != p.1) ++ [p]) []

/-- SerializeAttribute of the entry of a merged object, under its name in the output. -/
def entryOut (ns : Ns) (ce : Bool) (p : String × V) : R V (String × Option String) := do
  let nm := spreadName ns ce p.1
  let s ← serializeAttr S.toSCtx (isHtml ns && isBooleanAttr nm) nm p.2
  pure (nm, s)

/-- The attributes after a list of writes: a later one replaces an earlier one of the same name. -/
def writeAll (ws : List (String × Option String)) : List (String × String) :=
  ws.foldl (fun l w => updAttr l w.1 w.2) []

/-- The element data of what `restItem` collected and a list of attributes. -/
def dataOf (attrs : List (String × String)) (acc : AttrAcc V) : EData V :=
  { attrs, classes := classState acc.classBase acc.classDirBase acc.classDirs,
    style := styleState acc.styleBase acc.styleDirs, listeners := acc.listeners }

/-- The attributes of a start tag on the server: with a spread attribute, those of the merged object
    (attr.server.spread), each entry that is kept under its own name in the output, so that two keys that
    differ only in case give two attributes; without one, the writes of the items. -/
def srvAttrs (ns : Ns) (tag : String) (items : List Item) (sc : Scope V) : R V (List (String × String)) :=
  if items.any Item.isSpread then do
    let es ← mapR (srvEntries S ns sc) items
    let os ← mapR (entryOut S ns (isCE ns tag items)) ((mergeAll es.flatten).filter (kept S))
    pure (os.filterMap fun o => o.2.map (o.1, ·))
  else do
    let ws ← mapR (srvWrites S ns tag (isCE ns tag items) sc) items
    pure (writeAll ws.flatten)

/-- A start tag on the server (sec-attribute-runtime-server). Event attributes are not evaluated
    (event.server.omitted). -/
def srvTag (ns : Ns) (tag : String) (items : List Item) (sc : Scope V) : R V (Tag V) := do
  let as ← srvAttrs S ns tag items sc
  let acc ← (items.filter fun i => match i with
    | .plain (.event _ _) => false
    | _ => true).foldlM (restItem S (items.any Item.isSpread) sc) {}
  pure { d := dataOf as acc }

/-- The attributes of an element on the client that is not a custom element (sec-applyattribute; for the
    merged object of a start tag with a spread attribute, sec-applyspreadattributes step 6: names are
    normalized, functions are not applied, and the last entry of a name wins). -/
def cliAttrs (ns : Ns) (items : List Item) (sc : Scope V) : R V (List (String × String)) :=
  if items.any Item.isSpread then do
    let es ← mapR (srvEntries S ns sc) items
    let ws ← mapR (fun p => do
      let s ← if S.nullish p.2 then pure none else (do let s ← S.text p.2; pure (some s))
      pure (spreadName ns false p.1, s)) ((mergeAll es.flatten).filter (kept S))
    pure (writeAll ws)
  else do
    let ws ← mapR (fun i => match i with
      | .plain (.attr n v) => do
        let w ← attrValue S.srv sc v
        let o ← attrStringV S.srv n w
        pure [(n, if v == .bool then some "" else o)]
      | _ => pure []) items
    pure (writeAll ws.flatten)

/-- The attributes of an item that SetCustomElementData applies to (sec-custom-element-data-client): not
    `class`, `style`, event attributes and `autofocus`; for a spread attribute, the properties that
    sec-applyspreadattributes applies as attributes or properties, functions included. -/
def ceCalls (sc : Scope V) : Item → R V (List (String × V))
  | .plain (.attr n v) =>
    if n = "autofocus" then pure []
    else do
      let w ← attrValue S.srv sc v
      pure [(n, w)]
  | .plain _ => pure []
  | .spread e => do
    let o ← S.eval sc e
    let ps ← S.props o
    pure (ps.filter fun p => p.1 != "class" && p.1 != "style" && p.1 != "autofocus" &&
      !Pkg11Bindings04.skipName p.1)

/-- A start tag on the client (sec-attribute-runtime-client, sec-custom-element-data-client). -/
def cliTag (ns : Ns) (tag : String) (items : List Item) (sc : Scope V) : R V (Tag V) := do
  let sp := items.any Item.isSpread
  let acc ← items.foldlM (restItem S sp sc) {}
  if isCE ns tag items then do
    let cs ← mapR (ceCalls S sc) items
    pure { d := dataOf [] acc
           ce := some ⟨ceKey tag (isText items), sp, if sp then mergeAll cs.flatten else cs.flatten⟩ }
  else do
    let as ← cliAttrs S ns items sc
    pure { d := dataOf as acc }

/-- A start tag. -/
def tagOf (side : Side) (ns : Ns) (tag : String) (items : List Item) (sc : Scope V) : R V (Tag V) :=
  match side with
  | .client => cliTag S ns tag items sc
  | .server => srvTag S ns tag items sc

end tags

/-! ## Slots -/

/-- Whether a node of slot content renders anything (sec-slot-attribute): white space text does not. -/
def Node.renders : Node → Bool
  | .text ps => !ps.all fun p => match p with
      | .text s => s.toList.all isWS
      | .expr _ => false
  | _ => true

/-- Whether slot content renders anything. -/
def grpRenders (g : Group) : Bool := g.2.2.any Node.renders

/-- The children of a component element as `SvelteLegacy.Slots` divides them into slots. -/
def slotKids (groups : List Group) (snips : List Snip) : List SlotChild :=
  snips.map (fun s => .snippet s.1) ++ groups.map (fun g => .node g.1 (grpRenders g))

/-- The slot map that a component element passes (sec-slot-attribute, sec-legacy-slots-interop):
    the slot content that renders something, and the snippet blocks (`children` for the default slot) of
    the slots without such content. -/
def slotMap (groups : List Group) (snips : List Snip) (E : Env V) : List (String × Fill V) :=
  (groups.filter grpRenders).map (fun g => (g.1.getD "default", .content g.2.1 g.2.2 E)) ++
    snips.map (fun s => (if s.1 = "children" then "default" else s.1, .snippet s.2.1 s.2.2 E))

/-! ## Instances -/

/-- What a template renders. `slotEl` is a native `slot` element that the runtime creates
    (sec-instantiatehostedslot); a `block` and an `inst` (an instance of a component) have no node of
    their own. -/
inductive Out (V : Type) where
  | text (s : String)
  | el (ns : Ns) (tag : String) (t : Tag V) (kids : List (Out V))
  | slotEl (name : String) (kids : List (Out V))
  | block (b : Branch) (kids : List (Out V))
  | inst (name : String) (kids : List (Out V))

section run
variable (S : XCtx V)

/-- The variables of `let:` directives: properties of the slot props, or undefined. -/
def letBinds (lets : List (String × String)) (vs : List (String × V)) : List (String × V) :=
  lets.map fun l => (l.2, (vs.lookup l.1).getD S.undefined)

/-- The parameter of a snippet block that fills a slot: the object of the slot props
    (sec-legacy-slots-interop). -/
def paramBinds (p : Option String) (vs : List (String × V)) : List (String × V) :=
  match p with
  | some x => [(x, S.mkObj vs)]
  | none => []

/-- The values of the props of a component element, or of the slot props of a slot element. -/
def propVals (sc : Scope V) (ps : List (String × AVal)) : R V (List (String × V)) :=
  mapR (fun p => do
    let v ← attrValue S.srv sc p.2
    pure (p.1, v)) ps

/-- The props record of an instance: the props that are passed, and `$$host` for a hosted instance. -/
def record (vals : List (String × V)) (host : Option Host) : List (Key × V) :=
  vals.map (fun p => (.user p.1, p.2)) ++ (match host with
    | some _ => [(.host, S.hostV)]
    | none => [])

/-- The object of the rest element of `$props()`: the record without the excluded keys. -/
def restObj (excl : List Key) (rec : List (Key × V)) : V :=
  S.mkObj (rec.filterMap fun p =>
    if p.1 ∈ excl then none
    else match p.1 with
      | .user n => some (n, p.2)
      | .host => some ("$$host", p.2))

/-- The environment of a new instance of a module. -/
def instEnv (m : Module) (vals : List (String × V)) (slots : List (String × Fill V))
    (host : Option Host) : R V (Env V) := do
  let sc ← propScope S.srv [] ⟨m.props, []⟩ vals []
  let r := match m.rest with
    | some x => valBinds [(x, restObj S m.excl (record S vals host))]
    | none => []
  pure (.mk (r ++ sc) slots host)

variable (side : Side) (mods : String → Option Module)
  (call : Env V → List Node → R V (List (Out V)))

mutual
/-- The instances of the nodes of a fragment, in order. -/
def nodeL (E : Env V) : List Node → R V (List (Out V))
  | [] => pure []
  | n :: ns => do
    let a ← node E n
    let b ← nodeL E ns
    pure (a :: b)

/-- The instance of a node. The slot element is `$.slot`: on the client, in an instance hosted by an
    element with a shadow root, a native `slot` element with the fallback content
    (sec-instantiatehostedslot); otherwise RenderSlotElement (sec-renderslotelement). A component
    element creates an instance without a host. -/
def node (E : Env V) : Node → R V (Out V)
  | .text ps => do
    let s ← textRun S.srv E.sc ps
    pure (.text s)
  | .el ns tag items kids => do
    let t ← tagOf S side ns tag items E.sc
    let k ← nodeL E kids
    pure (.el ns tag t k)
  | .ifb e a b => do
    let v ← S.eval E.sc e
    if S.truthy v then do
      let k ← nodeL E a
      pure (.block .ifT k)
    else do
      let k ← nodeL E b
      pure (.block .ifF k)
  | .ifSlot name a b =>
    if (E.slots.lookup name).isSome then do
      let k ← nodeL E a
      pure (.block .ifT k)
    else do
      let k ← nodeL E b
      pure (.block .ifF k)
  | .each e x body => do
    let v ← S.eval E.sc e
    let vs ← S.list v
    let its ← mapR (fun w => do
      let k ← nodeL (E.push [(x, w)]) body
      pure (.block .key k)) vs
    pure (.block .each its)
  | .slot name ps fb =>
    if side = .client ∧ E.native = true then do
      let k ← nodeL E fb
      pure (.slotEl name k)
    else match E.slots.lookup name with
      | some (.content lets body E') => do
        let vs ← propVals S E.sc ps
        let k ← call (E'.push (letBinds S lets vs)) body
        pure (.block .call k)
      | some (.snippet p body E') => do
        let vs ← propVals S E.sc ps
        let k ← call (E'.push (paramBinds S p vs)) body
        pure (.block .call k)
      | none => do
        let k ← nodeL E fb
        pure (.block .call k)
  | .comp name ps groups snips => do
    let vals ← propVals S E.sc ps
    match mods name with
    | some m => do
      let E' ← instEnv S m vals (slotMap groups snips E) none
      let k ← call E' m.body
      pure (.inst name k)
    | none => throw (.model "unknown component")
end

end run

/-- A fragment, with at most `fuel` levels of instances and slot contents. -/
def run (S : XCtx V) (side : Side) (mods : String → Option Module) :
    Nat → Env V → List Node → R V (List (Out V))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, E, ns => nodeL S side mods (run S side mods n) E ns

/-- A new instance of the component `name` with the props `vals`: hosted (`some`, sec-host-connected
    step 11), or ordinary (`none`: sec-mount, sec-hydrate, sec-renderinstance). -/
def start (S : XCtx V) (side : Side) (mods : String → Option Module) (fuel : Nat) (name : String)
    (vals : List (String × V)) (host : Option Host) : R V (List (Out V)) :=
  match mods name with
  | some m => do
    let E ← instEnv S m vals [] host
    let k ← run S side mods fuel E m.body
    pure [.inst name k]
  | none => throw (.model "unknown component")

/-! ## The output of the server -/

mutual
/-- The server-rendered nodes of an instance, with hydration markers (`Server.lean`). -/
def Out.dnode {L : Type} (M : Markers) : Out V → List (DNode L)
  | .text s => if s = "" then [] else [.text s.toList]
  | .el ns tag t kids => [.element ns tag.toList (dAttrs t.d) [] (Out.dnodeL M kids)]
  | .slotEl name kids =>
    [.element .html "slot".toList (if name = "default" then [] else [("name".toList, name.toList)]) []
      (Out.dnodeL M kids)]
  | .block b kids => blk1 M b (Out.dnodeL M kids)
  | .inst _ kids => blk1 M .comp (Out.dnodeL M kids)
/-- `Out.dnode` of a list. -/
def Out.dnodeL {L : Type} (M : Markers) : List (Out V) → List (DNode L)
  | [] => []
  | x :: xs => x.dnode M ++ Out.dnodeL M xs
end

mutual
/-- The names of the components that have an instance, in the order of their creation. -/
def Out.insts : Out V → List String
  | .text _ => []
  | .el _ _ _ kids => Out.instsL kids
  | .slotEl _ kids => Out.instsL kids
  | .block _ kids => Out.instsL kids
  | .inst name kids => name :: Out.instsL kids
/-- `Out.insts` of a list. -/
def Out.instsL : List (Out V) → List String
  | [] => []
  | x :: xs => x.insts ++ Out.instsL xs
end

/-- The style sheets that the instances add, each once. -/
def stylesOf (style : Module → Option String) (mods : String → Option Module) (names : List String) :
    List String :=
  (names.eraseDups).filterMap fun n => (mods n).bind style

/-- The result of `render` (sec-render): the HTML of the body, and the style sheets in the head. -/
structure Rendered where
  body : Str
  styles : List String
deriving DecidableEq, Repr

/-- `render(component, { props })` of the server modules (sec-render, sec-renderinstance). -/
def renderApp (S : XCtx V) (M : Markers) (A : App) (injected : Bool) (o : Opts) (fuel : Nat)
    (name : String) (vals : List (String × V)) : R V Rendered := do
  let os ← start S .server (A.mod injected o) fuel name vals none
  pure ⟨serList (rootOut (L := Unit) M .root (Out.dnodeL M os)),
    stylesOf Module.serverStyle (A.mod injected o) (Out.instsL os)⟩

/-! ## Custom elements on the client -/

/-- The custom element registry: the keys that are defined (sec-setcustomelementdata step 3), and
    SetterNames of the elements with a key (sec-setternames). -/
structure Reg where
  defined : String → Bool
  setters : String → List String

/-- The first application of a spread property to a custom element (ce.data.spread): a property for
    which the element has a setter is assigned, unless it is undefined; functions, undefined and null do
    nothing on an element without the attribute, and null and undefined remove it. -/
def spreadAct (D : DOracle V) (setters : List String) (v : V) (name : String) : DataAct V :=
  if D.kind v = .undef then .nothing
  else if setters.contains name then .prop v
  else if D.kind v = .null then .removeAttr
  else if D.kind v = .function then .nothing
  else .setAttr (D.toStr v)

/-- The calls performed for one custom element: its key, and for each attribute what the call does. -/
structure Performed (V : Type) where
  key : String
  acts : List (String × DataAct V)

variable (S : XCtx V) (G : Reg)

/-- What the client does with the data of a custom element, in source order: SetCustomElementData for
    each attribute (`setCEData`), or the application of the merged object. `seen`: the keys that a call
    found defined before (step 3). -/
def perform (seen : List String) (c : CeData V) : Performed V × List String :=
  if c.spread then
    (⟨c.key, c.calls.map fun p => (p.1, spreadAct S.data (G.setters c.key) p.2 p.1)⟩, seen)
  else
    let r := ceRun S.data c.key (G.defined c.key) (G.setters c.key) ⟨seen, []⟩ c.calls
    (⟨c.key, r.1⟩, r.2.seen)

/-- The attributes of an element after the calls. -/
def applyActs (as : List (Str × Str)) (acts : List (String × DataAct V)) : List (Str × Str) :=
  (acts.foldl ceApply (as.map fun p => (String.ofList p.1, String.ofList p.2))).map
    fun p => (p.1.toList, p.2.toList)

/-- Nodes of the client, the calls performed on custom elements in document order, and the keys seen. -/
structure Made (V : Type) where
  nodes : List (DNode (Lis V))
  trace : List (Performed V)
  seen : List String

mutual
/-- The DOM that the client creates for an instance. -/
def fresh (M : Markers) (seen : List String) : Out V → Made V
  | .text s => ⟨[.text s.toList], [], seen⟩
  | .el ns tag t kids =>
    match t.ce with
    | some c =>
      let p := perform S G seen c
      let k := freshL M p.2 kids
      ⟨[.element ns tag.toList (applyActs (dAttrs t.d) p.1.acts) t.d.listeners k.nodes], p.1 :: k.trace, k.seen⟩
    | none =>
      let k := freshL M seen kids
      ⟨[.element ns tag.toList (dAttrs t.d) t.d.listeners k.nodes], k.trace, k.seen⟩
  | .slotEl name kids =>
    let k := freshL M seen kids
    ⟨[.element .html "slot".toList (if name = "default" then [] else [("name".toList, name.toList)]) []
      k.nodes], k.trace, k.seen⟩
  | .block b kids =>
    let k := freshL M seen kids
    ⟨blk1 M b k.nodes, k.trace, k.seen⟩
  | .inst _ kids =>
    let k := freshL M seen kids
    ⟨blk1 M .comp k.nodes, k.trace, k.seen⟩
/-- `fresh` of a list. -/
def freshL (M : Markers) (seen : List String) : List (Out V) → Made V
  | [] => ⟨[], [], seen⟩
  | x :: xs =>
    let a := fresh M seen x
    let b := freshL M a.seen xs
    ⟨a.nodes ++ b.nodes, a.trace ++ b.trace, b.seen⟩
end

/-- Hydrated nodes, with the server-rendered nodes that are not claimed yet. -/
structure Claimed (V : Type) extends Made V where
  left : List (DNode (Lis V))

/-- A block during hydration (sec-blocks-hydration): the server opened it with the marker of the same
    branch, and its content is claimed; or with another one, and the server content is removed and the
    content created (`new`, if.hydrate.mismatch). Anything else is a hydration mismatch. -/
def claimBlock (M : Markers) (b : Branch) (new : Made V)
    (cl : List (DNode (Lis V)) → Except HFail (Claimed V)) :
    List (DNode (Lis V)) → Except HFail (Claimed V)
  | .comment m :: rest =>
    if m = M.opening b then do
      let r ← cl rest
      match r.left with
      | .comment s :: .comment c :: rest' =>
        if s = M.sep ∧ c = M.close then
          pure ⟨⟨blk1 M b r.nodes, r.trace, r.seen⟩, rest'⟩
        else throw .mismatch
      | _ => throw .mismatch
    else if M.isOpen m then
      match skipBlock M 0 rest with
      | some (_, rest') => pure ⟨⟨blk1 M b new.nodes, new.trace, new.seen⟩, rest'⟩
      | none => throw .mismatch
    else throw .mismatch
  | _ => throw .mismatch

mutual
/-- Hydration of an instance with server-rendered nodes, whatever these are (sec-hydrateroot step 2,
    sec-hydration-repairs). A custom element claims an element: its `class` and `style` are repaired
    like those of another element, and the calls of `perform` are made with the values of the client, on
    the attributes that the server rendered (sec-custom-element-data-hydration). -/
def claim (M : Markers) (seen : List String) : Out V → List (DNode (Lis V)) → Except HFail (Claimed V)
  | .text s, .text _ :: rest => pure ⟨⟨[.text s.toList], [], seen⟩, rest⟩
  | .text s, ns => pure ⟨⟨[.text s.toList], [], seen⟩, ns⟩
  | .el _ _ t kids, .element ns' n' as' _ cs' :: rest =>
    match t.ce with
    | some c => do
      let p := perform S G seen c
      let k ← claimL M p.2 kids cs'
      if k.left.isEmpty then
        pure ⟨⟨[.element ns' n' (applyActs (setAll n' as' (dAttrs t.d)).1 p.1.acts) t.d.listeners k.nodes],
          p.1 :: k.trace, k.seen⟩, rest⟩
      else throw .mismatch
    | none => do
      let k ← claimL M seen kids cs'
      if k.left.isEmpty then
        pure ⟨⟨[.element ns' n' (repairAttrs n' as' (dAttrs t.d)).1 t.d.listeners k.nodes],
          k.trace, k.seen⟩, rest⟩
      else throw .mismatch
  | .el _ _ _ _, _ => throw .mismatch
  | .slotEl name kids, ns =>
    let k := fresh S G M seen (.slotEl name kids)
    pure ⟨k, ns⟩
  | .block b kids, ns => claimBlock M b (freshL S G M seen kids) (claimL M seen kids) ns
  | .inst _ kids, ns => claimBlock M .comp (freshL S G M seen kids) (claimL M seen kids) ns
/-- `claim` of a list. -/
def claimL (M : Markers) (seen : List String) :
    List (Out V) → List (DNode (Lis V)) → Except HFail (Claimed V)
  | [], ns => pure ⟨⟨[], [], seen⟩, ns⟩
  | x :: xs, ns => do
    let a ← claim M seen x ns
    let b ← claimL M a.seen xs a.left
    pure ⟨⟨a.nodes ++ b.nodes, a.trace ++ b.trace, b.seen⟩, b.left⟩
end

/-- The result of `mount` or `hydrate`: the children of the target, the calls performed on the custom
    elements among them, and the style sheets that the instances add; `adopted` is false when
    hydration failed and the component was mounted instead (api.hydrate.mismatch-recover). -/
structure Page (V : Type) where
  nodes : List (DNode (Lis V))
  trace : List (Performed V)
  styles : List String
  adopted : Bool

/-- `mount(component, { props })` of the client modules, or the instance that a host creates
    (`host`). -/
def mountApp (M : Markers) (A : App) (injected : Bool) (o : Opts) (fuel : Nat) (seen : List String)
    (name : String) (vals : List (String × V)) (host : Option Host := none) : R V (Page V) := do
  let os ← start S .client (A.mod injected o) fuel name vals host
  let d := freshL S G M seen os
  pure ⟨d.nodes, d.trace, stylesOf Module.clientStyle (A.mod injected o) (Out.instsL os), false⟩

/-- `hydrate(component, { target, props })` of the client modules over the children `target`, whatever
    they are (sec-hydrate). After a mismatch the component is mounted. -/
def hydrateApp (M : Markers) (A : App) (injected : Bool) (o : Opts) (fuel : Nat) (seen : List String)
    (name : String) (vals : List (String × V)) (target : List (DNode (Lis V))) : R V (Page V) := do
  let os ← start S .client (A.mod injected o) fuel name vals none
  let d := freshL S G M seen os
  let styles := stylesOf Module.clientStyle (A.mod injected o) (Out.instsL os)
  match findStart M target with
  | none => pure ⟨d.nodes, d.trace, styles, false⟩
  | some (before, after) =>
    match claimL S G M seen os after with
    | .ok r =>
      match r.left with
      | .comment c :: rest =>
        if c = M.close then
          pure ⟨before ++ .comment (M.opening .root) :: r.nodes ++ .comment c :: rest, r.trace, styles, true⟩
        else pure ⟨d.nodes, d.trace, styles, false⟩
      | _ => pure ⟨d.nodes, d.trace, styles, false⟩
    | .error _ => pure ⟨d.nodes, d.trace, styles, false⟩

end SvelteSSR.Pkg19CustomElements08
