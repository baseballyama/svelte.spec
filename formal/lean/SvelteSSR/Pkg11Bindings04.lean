/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: server rendering with bindings and spread attributes
  (sec-bind-server-rendering).

  `Server.lean` renders the core language of SvelteRender, whose start tags have no spread attributes
  and no `bind:` directives. The language of this file (`BNode`) has both, in every construct of that
  language, and components and snippets whose bodies use them. Its server rendering (`bNode`, `bssr`)
  is written like `sNode` and uses the same functions for JavaScript values, scopes, `class`, `style`
  and the serialization of attributes (`serializeAttr`), text and nodes (`serList`). New are

  * the items of a start tag, evaluated in source order into entries (`Entry`), of which there is at
    most one for each attribute name; an entry of a binding is not replaced by a spread attribute;
  * the content that a binding gives to an element in place of its children;
  * the value of a `select` (`Sel`), which the options of its content read;
  * the functions that a function binding calls: they are recorded in a log, and what a call returns
    may depend on the calls before it (`BCtx.invoke`), so that a getter with a state is a case of it.

  The theorems are in `Pkg11Bindings04Start.lean`, `Pkg11Bindings04Elements.lean`,
  `Pkg11Bindings04Tree.lean` and `Pkg11Bindings04Options.lean`.
-/
import SvelteSSR.Theorems
import SvelteRender.BindEventsExtServer

namespace SvelteSSR.Pkg11Bindings04

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.BindEventsExt (serverNo)

variable {V : Type}

/-! ## The language -/

/-- The expression of a `bind:` directive (sec-bindingaccessors): an assignment binding, or a
    function binding with the expressions of its getter and its setter. -/
inductive BExpr where
  | place (e : Js)
  | fn (get set : Js)
deriving Repr, BEq, Inhabited

/-- An item of a start tag: an attribute or directive of the core language, a spread attribute, or a
    `bind:` directive with its binding name (sec-bind-directive-syntax). -/
inductive BItem where
  | plain (a : RAttr)
  | spread (e : Js)
  | bind (name : String) (b : BExpr)
deriving Repr, BEq, Inhabited

/-- A node: `SvelteRender.RNode` with the start tags of this file. -/
inductive BNode where
  | text (parts : List TPart)
  | html (e : Js)
  | element (ns : Ns) (tag : String) (items : List BItem) (children : List BNode)
  | dynamic (ns : Ns) (tag : Js) (items : List BItem) (children : List BNode)
  | ifb (test : Js) (cons : List BNode) (alt : List BNode)
  | each (coll : Js) (ctx : Option Js) (index : Option String) (body : List BNode)
      (fallback : List BNode)
  | key (body : List BNode)
  | await (e : Js) (pending : List BNode) (thenPat : Option Js) (thenBody : List BNode)
  | snippet (name : String) (sid : Nat)
  | constTag (pat : Js) (init : Js)
  | render (callee : String) (args : List Js) (optional : Bool)
  /-- A component element. `this` is the expression of its `bind:this`, which `bNode` does not evaluate. -/
  | comp (name : String) (props : List (String × AVal)) (snippets : List (String × Nat))
      (this : Option BExpr)
  | boundary (failed : Option Nat) (children : List BNode)
deriving Repr, Inhabited

/-- A snippet block, as `SvelteRender.SnipDef`. -/
structure BSnip where
  params : Option Js
  body : List BNode
  group : List (String × Nat)
deriving Repr, Inhabited

/-- A component, as `SvelteRender.CompDef`. -/
structure BComp where
  props : List (String × Option Js)
  body : List BNode
deriving Repr, Inhabited

/-- A program, as `SvelteRender.Prog`. -/
structure BProg where
  snippets : List (Nat × BSnip)
  comps : List (String × BComp)
deriving Repr, Inhabited

/-- The table of sec-bind-targets-table: each binding name with its column "Server". -/
def bindingTable : List (String × Bool) :=
  [("value", true), ("checked", true), ("indeterminate", false), ("group", true), ("files", false),
   ("innerHTML", true), ("innerText", true), ("textContent", true), ("open", true),
   ("focused", false), ("clientWidth", false), ("clientHeight", false), ("offsetWidth", false),
   ("offsetHeight", false), ("contentRect", false), ("contentBoxSize", false),
   ("borderBoxSize", false), ("devicePixelContentBoxSize", false), ("currentTime", false),
   ("paused", false), ("volume", false), ("muted", false), ("playbackRate", false),
   ("duration", false), ("buffered", false), ("seekable", false), ("played", false),
   ("seeking", false), ("ended", false), ("readyState", false), ("videoWidth", false),
   ("videoHeight", false), ("naturalWidth", false), ("naturalHeight", false), ("innerWidth", false),
   ("innerHeight", false), ("outerWidth", false), ("outerHeight", false), ("scrollX", false),
   ("scrollY", false), ("online", false), ("devicePixelRatio", false), ("activeElement", false),
   ("fullscreenElement", false), ("pointerLockElement", false), ("visibilityState", false),
   ("this", false)]

/-! ## Values and calls -/

/-- The calls that rendering has made for function bindings, in order: the function and its
    arguments. -/
abbrev Calls (V : Type) := List (V × List V)

/-- What server rendering with bindings and spread attributes needs of JavaScript, besides `SCtx`:

* `invoke l f vs`: the call of `f` with the arguments `vs` after the calls `l`;
* `arr? v`: the elements of `v` if it is an Array;
* `includesOther v x`: the call of the method `includes` of a value that is not an Array, as a
  Boolean (a String has such a method; for a value without one it throws);
* `props v`: the own enumerable String-keyed properties of `v`, in order (none for a nullish value);
* `isFn v`: IsCallable(v). -/
structure BCtx (V : Type) extends SCtx V where
  invoke : Calls V → V → List V → R V V
  arr? : V → Option (List V)
  includesOther : V → V → R V Bool
  props : V → R V (List (String × V))
  isFn : V → Bool

/-- A computation of server rendering: from the calls made before it to its result and the calls made
    after it, which it keeps when it throws. -/
def M (V α : Type) := Calls V → Except (Err V) α × Calls V

instance : Monad (M V) where
  pure a := fun l => (.ok a, l)
  bind x f := fun l => match x l with
    | (.ok a, l') => f a l'
    | (.error e, l') => (.error e, l')

/-- A computation without calls. -/
def liftR {α : Type} (r : R V α) : M V α := fun l => (r, l)

/-- The call of a function, which is recorded. -/
def callFn (S : BCtx V) (f : V) (args : List V) : M V V := fun l => (S.invoke l f args, l ++ [(f, args)])

/-- The server value of a binding (sec-bind-server-rendering, bind.server.function): the value of the
    binding expression, or the result of the call of the getter without arguments. -/
def bindVal (S : BCtx V) (sc : Scope V) : BExpr → M V V
  | .place e => liftR (S.srv.eval sc e)
  | .fn g _ => do
    let f ← liftR (S.srv.eval sc g)
    callFn S f []

/-- `v.includes(x)` for a checkbox group (bind.server.group): for an Array, the SameValueZero search. -/
def includes (S : BCtx V) (v x : V) : R V Bool :=
  match S.arr? v with
  | some l => pure (l.any fun y => S.sameValueZero y x)
  | none => S.includesOther v x

/-! ## Start tags -/

/-- An attribute of a start tag after evaluation: its name in the output, its value, whether the value
    is undefined or null, the serialized value (none: omitted), and whether a binding gave it. -/
structure Entry (V : Type) where
  name : String
  val : V
  nul : Bool
  out : Option String
  bound : Bool

/-- What a binding of the content makes the element show: its children; what a `textarea` without a value
    shows; or a text, with whether it is escaped. -/
inductive Shown where
  | kids
  | dflt
  | text (c : String × Bool)
deriving Repr, DecidableEq

/-- What the items of a start tag have given so far: the entries, `class` and `style` as in
    `SvelteRender.attrStep`, and the content given by a binding (none without such a binding). -/
structure Start (V : Type) where
  entries : List (Entry V) := []
  rest : AttrAcc V := {}
  content : Option Shown := none

/-- The name of an attribute in the output (attr.server.serialize). -/
def keyOf (ns : Ns) (name : String) : String := if isHtml ns then name.toLower else name

/-- Add an entry: it replaces the entry of the same name, unless that one is of a binding and the new
    one is not (bind.server.spread). -/
def setEntry (e : Entry V) (l : List (Entry V)) : List (Entry V) :=
  if !e.bound && l.any (fun x => x.name == e.name && x.bound) then l
  else l.filter (fun x => x.name != e.name) ++ [e]

/-- The name under which `defaultValue` and `defaultChecked` of an `input` are serialized
    (attr.server.default-value). -/
def outName (tag nm : String) : String :=
  if tag == "input" then
    (if nm == "defaultvalue" then "value" else if nm == "defaultchecked" then "checked" else nm)
  else nm

/-- Attributes that are read but never converted to a String: the value and the default of a `select`
    (html.select.server), and the defaults on elements that have none. -/
def noAttr (tag nm : String) : Bool :=
  (nm == "value" && tag == "select") ||
    (nm == "defaultvalue" && !(tag == "input" || tag == "textarea")) ||
    (nm == "defaultchecked" && tag != "input")

/-- The serialization of an entry (none: omitted). -/
def entryOut (S : BCtx V) (ns : Ns) (tag nm : String) (w : V) : R V (Option String) :=
  if noAttr tag nm then pure none
  else serializeAttr S.toSCtx (isHtml ns && isBooleanAttr (outName tag nm)) (outName tag nm) w

/-- The entry of the value `w` for the attribute `nm`, serialized with SerializeAttribute
    (sec-serializeattribute). `w'` is the value to serialize: `w`, or undefined for an empty String
    that counts as absent. -/
def mkEntry (S : BCtx V) (ns : Ns) (tag nm : String) (bound : Bool) (w w' : V) : R V (Entry V) := do
  let o ← entryOut S ns tag nm w'
  pure ⟨nm, w, S.nullish w, o, bound⟩

/-- Whether the server omits a property of a spread object because of its name (attr.server.spread). -/
def skipName (k : String) : Bool :=
  k.startsWith "$$" || k == "" || k.toList.any (fun c => isWS c || c == '\r' || "\"'>/=".toList.contains c) ||
    (k.toLower.startsWith "on" && k.length > 2)

/-- One property of a spread object (attr.server.spread). `class` and `style` are converted as for an
    element with a spread attribute (`SvelteRender.attrStep`). -/
def spreadStep (S : BCtx V) (ns : Ns) (tag : String) (acc : Start V) (p : String × V) : R V (Start V) :=
  if S.isFn p.2 || skipName p.1 then pure acc
  else if p.1 == "class" then do
    let b ← S.srv.classOf true p.2
    pure { acc with rest := { acc.rest with classBase := some b, classDirBase := some b } }
  else if p.1 == "style" then do
    let b ← styleBaseV S.srv p.2
    pure { acc with rest := { acc.rest with styleBase := some b } }
  else do
    let e ← mkEntry S ns tag (keyOf ns p.1) false p.2 p.2
    pure { acc with entries := setEntry e acc.entries }

/-- The value of the attribute `name` if it is static text (sec-bind-targets-early-errors: "static
    text"; the comparison of the name is exact, bind.target.attribute-names). -/
def staticText (name : String) : List BItem → Option String
  | [] => none
  | .plain (.attr n (.text s)) :: is => if n == name then some s else staticText name is
  | _ :: is => staticText name is

/-- The `value` attribute of a start tag (bind.server.group). -/
def valueAttr : List BItem → Option AVal
  | [] => none
  | .plain (.attr n v) :: is => if n == "value" then some v else valueAttr is
  | _ :: is => valueAttr is

/-- A line feed before a String that starts with one: the HTML parser drops the first line feed of a
    `textarea` (html.textarea.server, bind.server.textarea). -/
def guardLF (s : String) : String :=
  match s.toList with
  | '\n' :: _ => "\n" ++ s
  | _ => s

/-- The content that a value gives an element that shows it as text (bind.server.textarea,
    bind.server.content); `area`: it is the value of a `textarea`. The children for a value whose ToString is
    empty, and for undefined and null, for which a `textarea` without children shows its `defaultValue`. -/
def textContent (S : BCtx V) (area : Bool) (v : V) : R V Shown :=
  if S.nullish v then pure (if area then .dflt else .kids)
  else do
    let s ← S.text v
    pure (if s = "" then .kids else .text (if area then guardLF s else s, true))

/-- What a `bind:` directive contributes to the start tag `items` of an element named `tag`
    (sec-bind-server-rendering). -/
def bindStep (S : BCtx V) (ns : Ns) (tag : String) (items : List BItem) (sc : Scope V)
    (acc : Start V) (name : String) (b : BExpr) : M V (Start V) :=
  if name ∈ serverNo then pure acc
  else if name = "value" ∧ tag = "input" ∧ staticText "type" items = some "file" then pure acc
  else if name = "group" then
    match valueAttr items with
    | none => pure acc
    | some a => do
      let sv ← bindVal S sc b
      let g ← liftR (attrValue S.srv sc a)
      let on ← liftR (if staticText "type" items = some "checkbox" then
          (if S.nullish sv then pure false else includes S sv g)
        else pure (S.strictEq sv g))
      let e : Entry V := ⟨"checked", g, false, if on then some "" else none, true⟩
      pure { acc with entries := setEntry e acc.entries }
  else do
    let sv ← bindVal S sc b
    if name = "textContent" ∨ name = "innerText" ∨ (name = "value" ∧ tag = "textarea") then do
      let c ← liftR (textContent S (name == "value") sv)
      pure { acc with content := some c }
    else if name = "innerHTML" then
      if S.truthy sv then do
        let s ← liftR (S.text sv)
        pure { acc with content := some (.text (s, false)) }
      else pure { acc with content := some .kids }
    else do
      let nm := keyOf ns name
      let w := if isBooleanAttr nm && S.string? sv == some "" then S.undefined else sv
      let e ← liftR (mkEntry S ns tag nm true sv w)
      pure { acc with entries := setEntry e acc.entries }

/-- One item of a start tag (sec-attribute-runtime-server), as `srvStep` for an attribute. An empty
    String as `defaultChecked` is falsy, so it is not rendered. -/
def itemStep (S : BCtx V) (ns : Ns) (tag : String) (spread : Bool) (items : List BItem) (sc : Scope V)
    (acc : Start V) : BItem → M V (Start V)
  | .plain (.attr name v) => liftR do
    let w ← attrValue S.srv sc v
    let nm := keyOf ns name
    let w' := if (boolCovered ns tag spread name v || nm == "defaultchecked") && S.string? w == some ""
      then S.undefined else w
    let e ← mkEntry S ns tag nm false w w'
    pure { acc with entries := setEntry e acc.entries }
  | .plain (.event _ _) => pure acc
  | .plain a => liftR do
    let r ← attrStep S.srv spread sc acc.rest a
    pure { acc with rest := r }
  | .spread e => liftR do
    let o ← S.srv.eval sc e
    let ps ← S.props o
    ps.foldlM (spreadStep S ns tag) acc
  | .bind name b => bindStep S ns tag items sc acc name b

/-- Is the item a spread attribute. -/
def isSpread : BItem → Bool
  | .spread _ => true
  | _ => false

/-- The items of a start tag in source order. `items` is the whole start tag. -/
def steps (S : BCtx V) (ns : Ns) (tag : String) (spread : Bool) (items : List BItem) (sc : Scope V) :
    List BItem → Start V → M V (Start V)
  | [], acc => pure acc
  | i :: is, acc => do
    let acc ← itemStep S ns tag spread items sc acc i
    steps S ns tag spread items sc is acc

/-- A start tag. -/
def startTag (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (items : List BItem) (sc : Scope V) :
    M V (Start V) :=
  steps S ns tag (dyn || items.any isSpread) items sc items {}

/-- The entry of an attribute name. -/
def findE (nm : String) (l : List (Entry V)) : Option (Entry V) := l.find? fun e => e.name == nm

/-- Whether an attribute has a value that is neither undefined nor null (attr.server.default-value). -/
def hasValue (nm : String) (l : List (Entry V)) : Bool := l.any fun e => e.name == nm && !e.nul

/-- The attribute that an entry gives (attr.server.default-value, html.select.server,
    html.textarea.server): the defaults of an `input` give `value` and `checked` when these have no
    value (`hv`, `hc`: whether they have one); `value` and the defaults of a `select` and a
    `textarea`, and the defaults of other elements, give none. -/
def emit (tag : String) (hv hc : Bool) (e : Entry V) : Option (String × String) :=
  if e.name = "defaultvalue" then
    (if tag = "input" ∧ hv = false then e.out.map (("value", ·)) else none)
  else if e.name = "defaultchecked" then
    (if tag = "input" ∧ hc = false then e.out.map (("checked", ·)) else none)
  else if e.name = "value" ∧ (tag = "textarea" ∨ tag = "select") then none
  else e.out.map ((e.name, ·))

/-- The attributes of the element, with `class` and `style` as `srvData` gives them. -/
def dataOf (tag : String) (t : Start V) : EData V :=
  { attrs := t.entries.filterMap (emit tag (hasValue "value" t.entries) (hasValue "checked" t.entries)),
    classes := classState t.rest.classBase t.rest.classDirBase t.rest.classDirs,
    style := styleState t.rest.styleBase t.rest.styleDirs, listeners := [] }

/-- The text of a `textarea` from the serialized value of an attribute (html.textarea.server). -/
def areaText (o : Option String) : Option (String × Bool) :=
  match o with
  | some s => if s = "" then none else some (guardLF s, true)
  | none => none

/-- What a `textarea` without a value and without children (`noKids`) shows: its `defaultValue`
    (html.textarea.server-default-value). -/
def areaDefault (noKids : Bool) (t : Start V) : Option (String × Bool) :=
  if noKids then areaText ((findE "defaultvalue" t.entries).bind (·.out)) else none

/-- The content that replaces the children (none: the children are rendered): that of a binding, or for
    a `textarea` without one, its `value`, or its `defaultValue` when it has no value and no children
    (html.textarea.server, html.textarea.server-default-value). `noKids`: it has no children. -/
def contentOf (tag : String) (noKids : Bool) (t : Start V) : Option (String × Bool) :=
  match t.content with
  | some (.text c) => some c
  | some .kids => none
  | some .dflt => areaDefault noKids t
  | none =>
    if tag = "textarea" then
      match findE "value" t.entries with
      | some e => if e.nul then areaDefault noKids t else areaText e.out
      | none => areaDefault noKids t
    else none

/-- The nodes of such a content: escaped text, or markup written verbatim. -/
def contentNodes {L : Type} (c : String × Bool) : List (DNode L) :=
  if c.1 = "" then [] else if c.2 then [.text c.1.toList] else [.raw c.1.toList]

/-! ## The options of a select -/

/-- What the options in the content of a `select` read (html.select.server): its value, and whether it
    has the `multiple` attribute. -/
structure Sel (V : Type) where
  val : V
  multiple : Bool

/-- The value of a `select` (bind.server.select, html.select.default-value): that of its `value`, or of
    its `defaultValue` when the value is undefined; none without either. -/
def selVal (S : BCtx V) (l : List (Entry V)) : Option V :=
  match findE "value" l, findE "defaultvalue" l with
  | some v, some d => some (if S.isUndefined v.val then d.val else v.val)
  | some v, none => some v.val
  | none, d => d.map (·.val)

/-- What the content of an element reads: that of the `select` itself, or what the element reads. -/
def childSel (S : BCtx V) (tag : String) (t : Start V) (sel : Option (Sel V)) : Option (Sel V) :=
  if tag = "select" then
    (selVal S t.entries).map fun v => ⟨v, (dataOf tag t).attrs.any (·.1 == "multiple")⟩
  else sel

/-- Whether an option with the value `v` matches (html.select.server-compare). -/
def matchesSel (S : BCtx V) (s : Sel V) (v : V) : Bool :=
  match s.multiple, S.arr? s.val with
  | true, some l => l.any fun y => S.sameValueZero y v
  | _, _ => S.strictEq v s.val

/-- The value of an option (html.select.server-compare): that of its `value`, else that of the
    expression tag that is its whole content, else its text; none for other contents. -/
def optionVal (S : BCtx V) (sc : Scope V) (l : List (Entry V)) (cs : List BNode) : R V (Option V) :=
  match findE "value" l with
  | some e => pure (some e.val)
  | none => match cs with
    | [] => pure (some (S.ofString ""))
    | [.text [.expr e]] => do
      let v ← S.srv.eval sc e
      pure (some v)
    | [.text ps] => do
      let s ← textRun S.srv sc ps
      pure (some (S.ofString s))
    | _ => pure none

/-- Whether the server adds the `selected` attribute to an option. -/
def optionOn (S : BCtx V) (sc : Scope V) (sel : Option (Sel V)) (t : Start V) (cs : List BNode) :
    R V Bool :=
  match sel with
  | none => pure false
  | some s => do
    let v ← optionVal S sc t.entries cs
    pure (match v with
      | some v => matchesSel S s v
      | none => false)

/-- The attributes of an option: `selected` is added when it matches and has none of its own. -/
def addSelected (on : Bool) (d : EData V) : EData V :=
  if on && !d.attrs.any (·.1 == "selected") then { d with attrs := d.attrs ++ [("selected", "")] } else d

/-! ## Nodes -/

/-- What a node declares for the scope of its fragment (`SvelteRender.fragScope`). -/
def declOf : BNode → RNode
  | .snippet n sid => .snippet n sid
  | .constTag p i => .constTag p i
  | _ => .text []

/-- The scope of the nodes of a fragment (`SvelteRender.fragScope`). -/
def bFragScope (S : BCtx V) (sc : Scope V) (ns : List BNode) : R V (Scope V) :=
  fragScope S.srv sc (ns.map declOf)

/-- `SvelteRender.mapR` for computations with calls. -/
def mapB {α β : Type} (f : α → M V β) : List α → M V (List β)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← mapB f as
    pure (b :: bs)

/-- Catch a thrown JavaScript value (svelte-boundary.server.failed). -/
def catchJs {α : Type} (x : M V α) (ok : α → M V α) (h : V → M V α) : M V α := fun l =>
  match x l with
  | (.ok a, l') => ok a l'
  | (.error (.js e), l') => h e l'
  | (.error e, l') => (.error e, l')

section server
variable (P : BProg) (S : BCtx V) (Mk : Markers) {L : Type}
  (call : Option (Sel V) → Scope V → List BNode → M V (List (DNode L)))

mutual
/-- The server output of the nodes of a fragment, in order (`SvelteSSR.sList`). `sel` is what options
    read: the value of the `select` around the fragment, if any. -/
def bList (sel : Option (Sel V)) (sc : Scope V) : List BNode → M V (List (DNode L))
  | [] => pure []
  | n :: ns => do
    let a ← bNode sel sc n
    let b ← bList sel sc ns
    pure (a ++ b)

/-- The server output of one node (`SvelteSSR.sNode`, sec-bind-server-rendering). -/
def bNode (sel : Option (Sel V)) (sc : Scope V) : BNode → M V (List (DNode L))
  | .text parts => liftR do
    let s ← textRun S.srv sc parts
    pure (if s = "" then [] else [.text s.toList])
  | .html e => liftR do
    let v ← S.srv.eval sc e
    let s ← S.srv.text v
    pure (blk1 Mk .html (if s = "" then [] else [.raw s.toList]))
  | .element ns tag items cs => do
    let t ← startTag S ns tag false items sc
    let kids ← match contentOf tag cs.isEmpty t with
      | some c => pure (contentNodes c)
      | none => do
        let s ← liftR (bFragScope S sc cs)
        bList (childSel S tag t sel) s cs
    let on ← liftR (if tag = "option" then optionOn S sc sel t cs else pure false)
    pure [.element ns tag.toList (dAttrs (addSelected on (dataOf tag t))) [] kids]
  | .dynamic ns te items cs => do
    let v ← liftR (S.srv.eval sc te)
    if S.srv.truthy v then
      match S.srv.string? v with
      | some t => do
        let st ← startTag S (creationNs ns t) (normTag (creationNs ns t) t) true items sc
        let kids ← match contentOf (normTag (creationNs ns t) t) cs.isEmpty st with
          | some c => pure (contentNodes c)
          | none => do
            let s ← liftR (bFragScope S sc cs)
            bList sel s cs
        let on ← liftR (if normTag (creationNs ns t) t = "option" then optionOn S sc sel st cs else pure false)
        pure (blk1 Mk .dynSome [.element (creationNs ns t) (normTag (creationNs ns t) t).toList
          (dAttrs (addSelected on (dataOf (normTag (creationNs ns t) t) st))) [] kids])
      | none => liftR (throw (.model "svelte:element: the tag is not a String"))
    else pure (blk1 Mk .dynNone [])
  | .ifb t c a => do
    let v ← liftR (S.srv.eval sc t)
    if S.srv.truthy v then do
      let s ← liftR (bFragScope S sc c)
      let k ← bList sel s c
      pure (blk1 Mk .ifT k)
    else do
      let s ← liftR (bFragScope S sc a)
      let k ← bList sel s a
      pure (blk1 Mk .ifF k)
  | .each coll ctx idx body fb => do
    let v ← liftR (S.srv.eval sc coll)
    let xs ← liftR (S.srv.list v)
    let scs ← liftR ((indexed xs 0).mapM (fun (x, i) => itemScope S.srv sc ctx idx x i))
    if xs.isEmpty then do
      let s ← liftR (bFragScope S sc fb)
      let f ← bList sel s fb
      pure (blk1 Mk .eachElse f)
    else do
      let parts ← mapB (fun s0 => do
        let s ← liftR (bFragScope S s0 body)
        bList sel s body) scs
      pure (rootOut Mk .each (itemsOut Mk parts))
  | .key body => do
    let s ← liftR (bFragScope S sc body)
    let c ← bList sel s body
    pure (blk1 Mk .key c)
  | .await e pend tp tb => do
    -- a rejection is never observed on the server: a thenable is pending (await.server.pending)
    let v ← liftR (S.srv.eval sc e)
    if S.isThenable v then do
      let s ← liftR (bFragScope S sc pend)
      let c ← bList sel s pend
      pure (blk1 Mk .await0 c)
    else do
      let bs ← liftR (match tp with
        | none => pure []
        | some p => S.srv.bind sc p v)
      let s ← liftR (bFragScope S (valBinds bs ++ sc) tb)
      let c ← bList sel s tb
      pure (blk1 Mk .await1 c)
  | .snippet _ _ => pure []
  | .constTag _ _ => pure []
  | .render f args opt =>
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← liftR (args.mapM (S.srv.eval sc))
      match P.snippets.lookup sid with
      | some d => do
        let s ← liftR (snippetScope S.srv clo ⟨d.params, [], d.group⟩ vs)
        let c ← call sel s d.body
        pure (blk1 Mk .call c)
      | none => liftR (throw (.model "unknown snippet"))
    | some (.val v) =>
      if opt && S.srv.nullish v then pure [] else liftR (throw (.model "render tag: not a snippet"))
    | none => if opt then pure [] else liftR (throw (.model "render tag: unknown snippet"))
  | .comp name props snips _ => do
    let vals ← liftR (props.mapM (fun (n, a) => do
      let v ← attrValue S.srv sc a
      pure (n, v)))
    match P.comps.lookup name with
    | some d => do
      let s ← liftR (propScope S.srv sc ⟨d.props, []⟩ vals snips)
      let c ← call sel s d.body
      pure (blk1 Mk .comp c)
    | none => liftR (throw (.model "unknown component"))
  | .boundary failed cs =>
    catchJs (do
        let s ← liftR (bFragScope S sc cs)
        bList sel s cs)
      (fun f => pure (blk1 Mk .boundary f))
      (fun e =>
        match failed, S.transformError with
        | some sid, some tf => match P.snippets.lookup sid with
          | some d => do
            let e' ← liftR (tf e)
            let s ← liftR (snippetScope S.srv sc ⟨d.params, [], d.group⟩ [e', S.noop])
            let c ← call sel s d.body
            pure (blk1 Mk .boundaryFailed c)
          | none => liftR (throw (.model "unknown snippet"))
        | _, _ => liftR (throw (.js e)))
end

end server

/-- The server output of a fragment in a scope, expanding components and snippets at most `fuel`
    levels deep (`SvelteSSR.sRender`). -/
def bRender (P : BProg) (S : BCtx V) (Mk : Markers) {L : Type} :
    Nat → Option (Sel V) → Scope V → List BNode → M V (List (DNode L))
  | 0, _, _, _ => liftR (throw (.model "recursion bound exhausted"))
  | n + 1, sel, sc, ns => do
    let s ← liftR (bFragScope S sc ns)
    bList P S Mk (bRender P S Mk n) sel s ns

/-- The `body` and the `head` of the server output (`SvelteSSR.ssr`, sec-rendercomponent) of a component
    whose template is `ns`, with the calls of getters and setters that rendering it makes. -/
def bssr (P : BProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List BNode) :
    M V (Str × Str) := do
  let out ← bRender (L := Unit) P S Mk fuel none sc ns
  pure (serList (rootOut Mk .root (dStripL out)), serList (dHeadL Mk out))

end SvelteSSR.Pkg11Bindings04
