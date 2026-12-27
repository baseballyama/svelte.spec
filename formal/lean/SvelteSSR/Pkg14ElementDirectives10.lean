/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: `use:`, `{@attach}`, `class:` and `style:` in
  server rendering (sec-use-directive-server, sec-attach-tag-server, sec-class-directive-server,
  sec-style-directive-server).

  The other server models receive start tags from which `use:` directives and attach tags have been removed. Here
  they stay in the start tag, with their expressions (`It.use`, `It.attach`), and in the props of a component
  element (`Pr.attach`), and the renderer meets them.

  * JavaScript is an oracle with a state (`Orc`): the evaluation of an expression, the conversion of a value to
    a String and the iteration of a value may do anything to the state and may throw. So whatever the renderer
    evaluates can be observed. `Orc.logged` is the oracle that also records each evaluated expression.
  * An object has properties under Strings and under Symbols (`PKey`). An attachment key is a Symbol
    (sec-attachment-keys).
  * `evalTag` evaluates a start tag to the values that it needs (`Tag`), `attrsOut` gives the attributes of the
    output: the class String of `toClass` (the String algorithm of 14-element-directives-03) and the style text
    of `styleText`.
  * `rN` renders a node, `rComp` a component: an instance script, a template with elements, `<svelte:element>`,
    `<svelte:window>`, `<svelte:document>` and `<svelte:body>`, blocks, components with content, and
    `{@render children()}`. The output is a list of DOM nodes with comments as hydration markers, and
    `serList` its HTML text.

  Theorems: `Pkg14ElementDirectives10Server.lean`.
-/
import SvelteSSR.RoundTrip
import SvelteRender.Pkg14ElementDirectives03
import SvelteSSR.Pkg14ElementDirectives10Css

namespace SvelteSSR.Pkg14ElementDirectives10

open SvelteRender (Ns cssName)
open SvelteRender.Pkg14ElementDirectives03 (toClass)

/-! ## JavaScript -/

/-- A property key: a String or a Symbol. -/
inductive PKey where
  | str (s : String)
  | sym (n : Nat)
deriving DecidableEq, Repr

/-- Whether a key is a String. -/
def PKey.isStr : PKey → Bool
  | .str _ => true
  | .sym _ => false

/-- A computation: it changes a state and gives a result, a JavaScript exception (`some v`), or the end of the
    model (`none`: unknown component, or components nested too deeply). -/
abbrev M (V H α : Type) := ExceptT (Option V) (StateM H) α

/-- The variables in scope. -/
abbrev Env (V : Type) := List (String × V)

/-- What the renderer takes from ECMAScript, for expressions `E`, values `V` and states `H`:
    evaluation; the own enumerable properties of a value, in order (none for a value that is not an object);
    a new object with given properties; ToBoolean; whether a value is undefined or null, a function,
    or absent as the value of a `style:` directive (sec-style-directive-runtime); ToString; ToClassValue
    (sec-toclassvalue); the items of a value in an each block. -/
structure Orc (E V H : Type) where
  eval : Env V → E → M V H V
  own : V → List (PKey × V)
  obj : List (PKey × V) → V
  truthy : V → Bool
  nullish : V → Bool
  isFn : V → Bool
  absent : V → Bool
  text : V → M V H String
  classValue : V → M V H V
  list : V → M V H (List V)

/-- The oracle that also records each expression that is evaluated. -/
def Orc.logged {E V H : Type} (O : Orc E V H) : Orc E V (H × List E) :=
  let lift {α : Type} (m : M V H α) : M V (H × List E) α := fun s => let r := m s.1; (r.1, r.2, s.2)
  { O with
    eval := fun env e s => let r := O.eval env e s.1; (r.1, r.2, s.2 ++ [e])
    text := fun v => lift (O.text v)
    classValue := fun v => lift (O.classValue v)
    list := fun v => lift (O.list v) }

/-! ## Templates -/

/-- An item of a start tag: an attribute; the `class` attribute, with whether its value is converted with
    ToClassValue (sec-classtokenset); the `style` attribute; a `class:` directive; a `style:` directive, with
    whether it has the modifier `important`; a spread attribute; a `use:` directive with its action reference
    and its parameter expression; an attach tag. -/
inductive It (E : Type) where
  | attr (name : String) (e : E)
  | classAttr (clsx : Bool) (e : E)
  | styleAttr (e : E)
  | classDir (name : String) (e : E)
  | styleDir (name : String) (e : E) (important : Bool)
  | spread (e : E)
  | use (ref : E) (arg : Option E)
  | attach (e : E)

/-- An item of the tag of a component: a prop, a spread attribute, an attach tag. -/
inductive Pr (E : Type) where
  | prop (name : String) (e : E)
  | spread (e : E)
  | attach (e : E)

/-- A node of a template; `hash` is the scoping class of an element, if it has one. -/
inductive Nd (E : Type) where
  | text (e : E)
  | el (ns : Ns) (tag : String) (hash : Option String) (items : List (It E)) (kids : List (Nd E))
  | dyn (ns : Ns) (tag : E) (hash : Option String) (items : List (It E)) (kids : List (Nd E))
  | special (name : String) (items : List (It E))
  | ifb (test : E) (a b : List (Nd E))
  | each (coll : E) (name : String) (body fallback : List (Nd E))
  | key (e : E) (body : List (Nd E))
  | comp (name : String) (props : List (Pr E)) (kids : List (Nd E))
  | children

/-- A component: the declarations of its instance script, in order, and its template. -/
structure Comp (E : Type) where
  script : List (String × E)
  body : List (Nd E)

/-- A program: its components. -/
abbrev Prog (E : Type) := List (String × Comp E)

/-! ## Start tags -/

/-- The values of a start tag: the attributes, the class value with whether it is converted with ToClassValue, the
    conditions of the `class:` directives, the style value, and the values of the `style:` directives. -/
structure Vals (V : Type) where
  attrs : List (String × V) := []
  cls : Option (Bool × V) := none
  dirs : List (String × Bool) := []
  sty : Option V := none
  sdirs : List (String × V × Bool) := []

/-- Sets a value: at the place of an earlier value with the same name, or at the end (object spread). -/
def put {α : Type} (l : List (String × α)) (n : String) (v : α) : List (String × α) :=
  if l.any (·.1 == n) then l.map (fun a => if a.1 = n then (n, v) else a) else l ++ [(n, v)]

/-- Whether a property of a spread object is never an attribute because of its name (sec-serializeattribute,
    event.spread.server): the empty name, a name that starts with `$$`, a name with a character that no
    attribute name has, or the name of an event handler. -/
def noAttr (n : String) : Bool :=
  n == "" || n.startsWith "$$" || n.any (fun (c : Char) => c.isWhitespace || "'\">/=".contains c) ||
    (n.toLower.startsWith "on" && n.length > 2)

section tag
variable {E V H : Type} (O : Orc E V H)

/-- A value under a name of the merged object. `class` and `style` go to their own places; of values under one
    name the last one stays. In HTML the name of an attribute is written in lowercase. -/
def setKey (ns : Ns) (a : Vals V) (n : String) (v : V) : Vals V :=
  let k := if ns == .html then n.toLower else n
  if n = "class" then { a with cls := some (true, v) }
  else if n = "style" then { a with sty := some v }
  else if k.toLower = "class" ∨ k.toLower = "style" then a
  else { a with attrs := put a.attrs k v }

/-- One property of a spread object (sec-applyspreadattributes, attach.key.server): a property under a Symbol
    gives nothing. -/
def spreadStep (ns : Ns) (a : Vals V) (p : PKey × V) : Vals V :=
  match p.1 with
  | .sym _ => a
  | .str n => if n ≠ "class" ∧ n ≠ "style" ∧ noAttr n = true then a else setKey ns a n p.2

/-- One item of a start tag, in source order. `own` gives the own properties of a spread object. A `use:`
    directive and an attach tag are passed over: neither the action reference nor an expression is evaluated
    (use.server, attach.server). `sp`: the class value is always converted (sec-classtokenset). -/
def itemStep (own : V → List (PKey × V)) (ns : Ns) (sp : Bool) (env : Env V) (a : Vals V) :
    It E → M V H (Vals V)
  | .attr n e => do
    let v ← O.eval env e
    pure (setKey ns a n v)
  | .classAttr c e => do
    let v ← O.eval env e
    pure { a with cls := some (c || sp, v) }
  | .styleAttr e => do
    let v ← O.eval env e
    pure { a with sty := some v }
  | .classDir n e => do
    let v ← O.eval env e
    pure { a with dirs := a.dirs ++ [(n, O.truthy v)] }
  | .styleDir n e i => do
    let v ← O.eval env e
    pure { a with sdirs := a.sdirs ++ [(cssName n, v, i)] }
  | .spread e => do
    let v ← O.eval env e
    pure ((own v).foldl (spreadStep ns) a)
  | .use _ _ => pure a
  | .attach _ => pure a

/-- Whether an item is a spread attribute. -/
def It.isSpread : It E → Bool
  | .spread _ => true
  | _ => false

/-- A start tag with all values as Strings: the attributes of the output other than `class` and `style`; the
    base and the directives of ClassTokenSet (sec-classtokenset); the base and the directives of
    StyleDeclarations (sec-styledeclarations), with their CSS names. -/
structure Tag where
  attrs : List (String × String) := []
  base : Option String := none
  dirs : List (String × Bool) := []
  sbase : Option String := none
  sdirs : List (String × Option String × Bool) := []
deriving Repr, DecidableEq

/-- SerializeAttribute (sec-serializeattribute) without the escaping: the value in the output, or none. -/
def attrText (ns : Ns) (n : String) (v : V) : M V H (Option String) :=
  if O.nullish v then pure none
  else if ns == .html && isBooleanAttrName n then
    if O.truthy v then pure (some "") else do
      let s ← O.text v
      pure (if O.absent v then some s else none)
  else do
    let s ← O.text v
    pure (some s)
where
  /-- The boolean attribute names that the generated tests use (attr.server.boolean). -/
  isBooleanAttrName (n : String) : Bool := ["disabled", "hidden", "checked", "open", "inert"].contains n

/-- The String of a value that is neither undefined nor null. -/
def textOpt (v : V) : M V H (Option String) :=
  if O.nullish v then pure none else do
    let s ← O.text v
    pure (some s)

/-- The attributes that are present, with their values. -/
def attrsText (ns : Ns) : List (String × V) → M V H (List (String × String))
  | [] => pure []
  | (n, v) :: as => do
    let s ← attrText O ns n v
    let r ← attrsText ns as
    pure (match s with
      | some s => (n, s) :: r
      | none => r)

/-- The Strings of the values of the `style:` directives; none for an absent value. -/
def sdirsText : List (String × V × Bool) → M V H (List (String × Option String × Bool))
  | [] => pure []
  | (n, v, i) :: ds => do
    let s ← (if O.absent v then pure none else some <$> O.text v)
    let r ← sdirsText ds
    pure ((n, s, i) :: r)

/-- The class value (sec-classtokenset), converted with ToClassValue if `c`, as a String. -/
def classText (c : Bool) (v : V) : M V H (Option String) := do
  let w ← (if c then O.classValue v else pure v)
  textOpt O w

/-- The conversions of the values of a start tag to Strings. The style value is converted if it is truthy
    when there are `style:` directives (sec-styledeclarations step 3). -/
def tagText (ns : Ns) (a : Vals V) : M V H Tag := do
  let attrs ← attrsText O ns a.attrs
  let base ← a.cls.elim (pure none) (fun p => classText O p.1 p.2)
  let sbase ← (if !a.sdirs.isEmpty && !(a.sty.elim false O.truthy) then pure none
    else a.sty.elim (pure none) (textOpt O))
  let sdirs ← sdirsText O a.sdirs
  pure { attrs, base, dirs := a.dirs, sbase, sdirs }

/-- The values without the attributes that are functions (attr.server.spread). -/
def Vals.noFns (a : Vals V) : Vals V := { a with attrs := a.attrs.filter fun p => !O.isFn p.2 }

/-- The evaluation of a start tag. With a spread attribute, the attributes of the merged object that are functions are
    omitted. -/
def evalTag (own : V → List (PKey × V)) (ns : Ns) (sp : Bool) (env : Env V) (items : List (It E)) :
    M V H Tag := do
  let a ← items.foldlM (itemStep O own ns (sp || items.any It.isSpread) env) {}
  tagText O ns (if items.any It.isSpread then a.noFns O else a)

end tag

/-- `class` -/
def classKey : Str := "class".toList
/-- `style` -/
def styleKey : Str := "style".toList

/-- The value of the `style` attribute, or none: the String of the value without directives, otherwise
    `styleText`. -/
def styleOut (t : Tag) : Option String :=
  if t.sdirs.isEmpty then t.sbase else styleText t.sbase t.sdirs

/-- The attributes of an element in the output (class.server, style.server): name and value, unescaped. -/
def attrsOut (hash : Option String) (t : Tag) : List (Str × Str) :=
  t.attrs.map (fun a => (a.1.toList, a.2.toList)) ++
    ((toClass t.base hash t.dirs).map fun s => (classKey, s.toList)).toList ++
    ((styleOut t).map fun s => (styleKey, s.toList)).toList

/-! ## Components and templates -/

/-- The output: DOM nodes, with comments for the hydration markers. -/
abbrev Out := List (DNode Unit)

/-- A block or a component in the output: its content between two markers. -/
def blk (o : Out) : Out := .comment ['['] :: o ++ [.comment [']']]

/-- The outputs of a computation for each member of a list, in order. -/
def concatM {V H α : Type} (f : α → M V H Out) : List α → M V H Out
  | [] => pure []
  | x :: xs => do
    let a ← f x
    let b ← concatM f xs
    pure (a ++ b)

section server
variable {E V H : Type} (O : Orc E V H) (own : V → List (PKey × V))

/-- The properties of a props object (sec-createcomponentprops), on the server: an attach tag is not
    evaluated and adds no property (attach.server). -/
def propsOf (env : Env V) : List (Pr E) → M V H (List (PKey × V))
  | [] => pure []
  | .prop n e :: ps => do
    let v ← O.eval env e
    let r ← propsOf env ps
    pure ((.str n, v) :: r)
  | .spread e :: ps => do
    let v ← O.eval env e
    let r ← propsOf env ps
    pure (O.own v ++ r)
  | .attach _ :: ps => propsOf env ps

variable (call : String → V → M V H Out → M V H Out)

mutual
/-- The output of a node (sec-ssr-construct-output). `ch` renders the content that the component received.
    `own` gives the properties of the objects that are spread onto elements. The content of an element
    comes after its start tag; the expression of a key block is not evaluated. -/
def rN (ch : M V H Out) (env : Env V) : Nd E → M V H Out
  | .text e => do
    let v ← O.eval env e
    let s ← (if O.nullish v then pure "" else O.text v)
    pure (if s = "" then [] else [.text s.toList])
  | .el ns tag hash items kids => do
    let t ← evalTag O own ns false env items
    let k ← rL ch env kids
    pure [.element ns tag.toList (attrsOut hash t) [] k]
  | .dyn ns e hash items kids => do
    let v ← O.eval env e
    if O.truthy v then do
      let tag ← O.text v
      let t ← evalTag O own ns true env items
      let k ← rL ch env kids
      pure (blk [.element ns tag.toList (attrsOut hash t) [] k])
    else pure (blk [])
  | .special _ _ => pure []
  | .ifb e a b => do
    let v ← O.eval env e
    let o ← (if O.truthy v then rL ch env a else rL ch env b)
    pure (blk o)
  | .each e x body fb => do
    let v ← O.eval env e
    let xs ← O.list v
    if xs.isEmpty then do
      let o ← rL ch env fb
      pure (blk o)
    else do
      let os ← concatM (fun y => rL ch ((x, y) :: env) body) xs
      pure (blk os)
  | .key _ body => do
    let o ← rL ch env body
    pure (blk o)
  | .comp n ps kids => do
    let props ← propsOf O env ps
    let o ← call n (O.obj props) (rL ch env kids)
    pure (blk o)
  | .children => do
    let o ← ch
    pure (blk o)

/-- The output of the nodes of a fragment, in order. -/
def rL (ch : M V H Out) (env : Env V) : List (Nd E) → M V H Out
  | [] => pure []
  | n :: ns => do
    let a ← rN ch env n
    let b ← rL ch env ns
    pure (a ++ b)
end

end server

section comp
variable {E V H : Type} (O : Orc E V H) (own : V → List (PKey × V)) (P : Prog E)

/-- The declarations of an instance script, in order. -/
def runScript (env : Env V) : List (String × E) → M V H (Env V)
  | [] => pure env
  | (x, e) :: ds => do
    let v ← O.eval env e
    runScript ((x, v) :: env) ds

/-- An instance of the component `n` (sec-component-instantiation-server) with the props object `props`,
    which is the variable `$$props`, and the content `ch`; at most `fuel` components deep. -/
def rComp : Nat → String → V → M V H Out → M V H Out
  | 0, _, _, _ => throw none
  | f + 1, n, props, ch => match P.lookup n with
    | none => throw none
    | some c => do
      let env ← runScript O [("$$props", props)] c.script
      rL O own (rComp f) ch env c.body

/-- **Server rendering** of the component `n` with a props object (sec-rendercomponent): the nodes of the
    `body`. -/
def render (fuel : Nat) (n : String) (props : V) : M V H Out := rComp O own P fuel n props (pure [])

/-- The `body` as text. -/
def renderHtml (fuel : Nat) (n : String) (props : V) : M V H Str := do
  let o ← render O own P fuel n props
  pure (serList o)

end comp

/-! ## The program without actions and attachments -/

section
variable {E : Type}

/-- The items other than `use:` directives and attach tags. -/
def It.stays : It E → Bool
  | .use _ _ => false
  | .attach _ => false
  | _ => true

/-- The items of a component tag other than attach tags. -/
def Pr.stays : Pr E → Bool
  | .attach _ => false
  | _ => true

mutual
/-- The node without the `use:` directives and attach tags in it. -/
def Nd.strip : Nd E → Nd E
  | .text e => .text e
  | .el ns t h is ks => .el ns t h (is.filter It.stays) (stripL ks)
  | .dyn ns e h is ks => .dyn ns e h (is.filter It.stays) (stripL ks)
  | .special n is => .special n (is.filter It.stays)
  | .ifb e a b => .ifb e (stripL a) (stripL b)
  | .each e x b f => .each e x (stripL b) (stripL f)
  | .key e b => .key e (stripL b)
  | .comp n ps ks => .comp n (ps.filter Pr.stays) (stripL ks)
  | .children => .children
/-- `Nd.strip` of each node. -/
def stripL : List (Nd E) → List (Nd E)
  | [] => []
  | n :: ns => n.strip :: stripL ns
end

/-- The program without `use:` directives and attach tags. -/
def stripP (P : Prog E) : Prog E := P.map fun c => (c.1, ⟨c.2.script, stripL c.2.body⟩)

/-- The expressions of an item that rendering may evaluate: those of `use:` directives and attach tags are not
    among them. -/
def It.exprs : It E → List E
  | .attr _ e => [e]
  | .classAttr _ e => [e]
  | .styleAttr e => [e]
  | .classDir _ e => [e]
  | .styleDir _ e _ => [e]
  | .spread e => [e]
  | .use _ _ => []
  | .attach _ => []

/-- The expressions of an item of a component tag that rendering may evaluate. -/
def Pr.exprs : Pr E → List E
  | .prop _ e => [e]
  | .spread e => [e]
  | .attach _ => []

mutual
/-- The expressions in a node that rendering may evaluate: not those of `use:` directives and attach tags, of
    `<svelte:window>`, `<svelte:document>` and `<svelte:body>`, and of a key block. -/
def Nd.exprs : Nd E → List E
  | .text e => [e]
  | .el _ _ _ is ks => is.flatMap It.exprs ++ exprsL ks
  | .dyn _ e _ is ks => e :: is.flatMap It.exprs ++ exprsL ks
  | .special _ _ => []
  | .ifb e a b => e :: exprsL a ++ exprsL b
  | .each e _ b f => e :: exprsL b ++ exprsL f
  | .key _ b => exprsL b
  | .comp _ ps ks => ps.flatMap Pr.exprs ++ exprsL ks
  | .children => []
/-- `Nd.exprs` of each node. -/
def exprsL : List (Nd E) → List E
  | [] => []
  | n :: ns => n.exprs ++ exprsL ns
end

/-- The expressions of a program that rendering may evaluate. -/
def exprsP (P : Prog E) : List E := P.flatMap fun c => c.2.script.map (·.2) ++ exprsL c.2.body

/-- A start tag: the namespace, whether it is that of a `<svelte:element>`, the scoping class and the items. -/
structure Start (E : Type) where
  ns : Ns
  dyn : Bool
  hash : Option String
  items : List (It E)

mutual
/-- The start tags in a node. -/
def Nd.starts : Nd E → List (Start E)
  | .text _ => []
  | .el ns _ h is ks => ⟨ns, false, h, is⟩ :: startsL ks
  | .dyn ns _ h is ks => ⟨ns, true, h, is⟩ :: startsL ks
  | .special _ _ => []
  | .ifb _ a b => startsL a ++ startsL b
  | .each _ _ b f => startsL b ++ startsL f
  | .key _ b => startsL b
  | .comp _ _ ks => startsL ks
  | .children => []
/-- The start tags in the nodes of a fragment. -/
def startsL : List (Nd E) → List (Start E)
  | [] => []
  | n :: ns => n.starts ++ startsL ns
end

/-- The start tags of a program. -/
def startsP (P : Prog E) : List (Start E) := P.flatMap fun c => startsL c.2.body

end

/-- An element of the DOM: its namespace, its name and its attributes. -/
abbrev Elem := Ns × Str × List (Str × Str)

mutual
/-- The elements in a node, in document order. -/
def elems {L : Type} : DNode L → List Elem
  | .element ns n as _ ks => (ns, n, as) :: elemsL ks
  | _ => []
/-- The elements in the nodes of a list. -/
def elemsL {L : Type} : List (DNode L) → List Elem
  | [] => []
  | x :: xs => elems x ++ elemsL xs
end

/-- The attribute `k` of an element. -/
def attrOf (k : Str) (as : List (Str × Str)) : Option String := (as.lookup k).map String.ofList

end SvelteSSR.Pkg14ElementDirectives10
