/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: the HTML tag (sec-html-tag) on the client, on the
  server and in hydration.

  The model of `SvelteRender` keeps the markup of an HTML tag as one opaque node. Here the markup is parsed:

  * `Parser`: the HTML fragment parsing algorithm, an oracle that gets the context element (`Ctx`) and the String;
  * `D`: DOM nodes with identities; a `script` element knows whether its "already started" flag is set;
  * `runTag`: one run of the effect of RenderHtmlTag (sec-renderhtmltag) on the list of the children of the
    parent, step by step: the comparison with the previous value, the removal of the previous nodes, the
    container and its namespace, the insertion before the anchor, or `innerHTML` of the parent for a sole tag;
  * `T`: templates whose fragments have a namespace and whose sole HTML tags are known
    (`Pkg10TemplateTags13Lower.lean` computes both from the abstract syntax);
  * `mL`, `uL`: mount and update of a template: every HTML tag runs `runTag`;
  * `srvL`, `out`: the server output (sec-html-tag-server), with the hydration markers of an HTML tag;
  * `hydL`: hydration over the server output (sec-html-tag-hydration), with its warnings.

  Values and their operations are the oracle `JS V`; the value of an expression is given by an environment
  `Env V`, a new one for each update.
-/
import SvelteRender.UnifyLower
import SvelteRender.Attrs
import SvelteSSR.Basic

namespace SvelteSSR.Pkg10TemplateTags13

open SvelteCore
open SvelteRender (Ns normTag creationNs)

set_option autoImplicit false

/-! ## Values -/

/-- Why a run ends: a JavaScript exception, or an instance that does not belong to the template. -/
inductive Err (V : Type) where
  | js (e : V)
  | shape

abbrev R (V : Type) := Except (Err V)

/-- The operations on values that the HTML tag uses (sec-renderhtmltag): the test for `undefined` and `null`,
    IsStrictlyEqual, ToString (which throws for a Symbol), the empty String; and for `{#if}` and
    `svelte:element` ToBoolean and the String of a String value. -/
structure JS (V : Type) where
  nullish : V → Bool
  truthy : V → Bool
  strictEq : V → V → Bool
  toStr : V → R V String
  str? : V → Option String
  empty : V

/-- The values of the expressions of the template at one time. -/
abbrev Env (V : Type) := Js → R V V

/-- Step 2.a of RenderHtmlTag: `undefined` and `null` become the empty String (html-tag.nullish). -/
def norm {V : Type} (J : JS V) (v : V) : V := if J.nullish v then J.empty else v

/-! ## Parsed markup and DOM nodes -/

/-- A context element of the HTML fragment parsing algorithm: its namespace and its local name. -/
structure Ctx where
  ns : Ns
  name : String
deriving DecidableEq, Repr

/-- A node without identity: what the parser gives, and what the DOM shows. -/
inductive F where
  | text (s : String)
  | comment (s : String)
  | elem (ns : Ns) (name : String) (attrs : List (String × String)) (kids : List F)

/-- The HTML fragment parsing algorithm (HTML, parsing-html-fragments): the nodes for a String in the context of
    an element. An oracle. -/
abbrev Parser := Ctx → String → List F

/-- A DOM node. `anchor` is the comment that marks the place of an HTML tag; `comment` is a comment of the
    markup. `started` is the "already started" flag of an element: a `script` element with the flag never runs. -/
inductive D where
  | text (id : Nat) (s : String)
  | comment (id : Nat) (s : String)
  | anchor (id : Nat)
  | elem (id : Nat) (ns : Ns) (name : String) (attrs : List (String × String)) (started : Bool) (kids : List D)

/-- The identity of a node. -/
def D.id : D → Nat
  | .text i _ | .comment i _ | .anchor i | .elem i _ _ _ _ _ => i

mutual
/-- What a node shows: the node without its identity; an anchor shows nothing. -/
def D.strip : D → List F
  | .text _ s => [.text s]
  | .comment _ s => [.comment s]
  | .anchor _ => []
  | .elem _ ns n as _ ks => [.elem ns n as (stripL ks)]
def stripL : List D → List F
  | [] => []
  | d :: ds => d.strip ++ stripL ds
end

mutual
/-- Create the DOM node of a parsed node, with identities from `n` on. `started` is the flag for its elements. -/
def create (started : Bool) : F → Nat → D × Nat
  | .text s, n => (.text n s, n + 1)
  | .comment s, n => (.comment n s, n + 1)
  | .elem ns nm as ks, n =>
    let r := createL started ks (n + 1)
    (.elem n ns nm as started r.1, r.2)
def createL (started : Bool) : List F → Nat → List D × Nat
  | [], n => ([], n)
  | f :: fs, n =>
    let a := create started f n
    let b := createL started fs a.2
    (a.1 :: b.1, b.2)
end

mutual
/-- The `script` elements of a node that run when it is inserted into the document (HTML, prepare the script
    element): those without the flag. -/
def D.runs : D → List Nat
  | .text .. | .comment .. | .anchor _ => []
  | .elem i _ n _ st ks => (if n == "script" && !st then [i] else []) ++ runsL ks
def runsL : List D → List Nat
  | [] => []
  | d :: ds => d.runs ++ runsL ds
end

/-- The state of the document: the next free identity, and the `script` elements that ran, in order. -/
structure W where
  next : Nat
  ran : List Nat

/-- Setting `innerHTML` of an element with the context `c` (HTML, the innerHTML setter): the String is parsed as a
    fragment, and the parser sets the "already started" flag of the elements it creates for a fragment. -/
def setInner (P : Parser) (c : Ctx) (s : String) (w : W) : List D × W :=
  let r := createL true (P c s) w.next
  (r.1, { w with next := r.2 })

/-- The nodes `ds` are inserted into the document: their scripts without the flag run. -/
def inserted (ds : List D) (w : W) : W := { w with ran := w.ran ++ runsL ds }

/-- Insert `new` before the node `a` of a list of children. -/
def insertBefore (a : Nat) (new : List D) : List D → List D
  | [] => new
  | d :: ds => if d.id == a then new ++ d :: ds else d :: insertBefore a new ds

/-! ## The effect of an HTML tag -/

/-- An HTML tag: its expression, and whether a `svelte-ignore hydration_html_changed` comment covers it. -/
structure Html where
  expr : Js
  ignored : Bool

/-- What the effect of an HTML tag keeps (sec-renderhtmltag step 1): the previous value and the identities of the
    nodes it inserted. -/
structure St (V : Type) where
  prev : V
  nodes : List Nat

section
variable {V : Type} (J : JS V) (P : Parser)

/-- **One run of the effect of RenderHtmlTag** (sec-renderhtmltag step 2) for the value `v0` of the expression, on
    the children `kids` of the parent of the tag. `sole` is none for a tag that is not sole: then `c` is the
    context of the container of step 2.g and `a` the anchor. For a sole tag `c` is the parent itself. -/
def runTag (sole : Bool) (c : Ctx) (a : Nat) (st : St V) (v0 : V) (kids : List D) (w : W) :
    R V (St V × List D × W) :=
  let v := norm J v0
  if J.strictEq v st.prev then .ok (st, kids, w)
  else if sole then do
    let s ← J.toStr v
    let r := setInner P c s w
    pure (⟨v, r.1.map D.id⟩, r.1, inserted r.1 r.2)
  else
    let kids := kids.filter fun d => !st.nodes.contains d.id
    if J.strictEq v J.empty then .ok (⟨v, []⟩, kids, w)
    else do
      let s ← J.toStr v
      let r := setInner P c s w
      pure (⟨v, r.1.map D.id⟩, insertBefore a r.1 kids, inserted r.1 r.2)

/-! ## Templates and instances -/

/-- A part of a text run. -/
inductive Part where
  | text (s : String)
  | expr (e : Js)

/-- A template after its static semantics: `html h c` is an HTML tag that is not sole, with the context of its
    container; `sole` is an element of the DOM namespace `ns` whose child is the sole HTML tag `h`; `dyn` is a
    `svelte:element` with its static namespace. -/
inductive T where
  | text (parts : List Part)
  | html (h : Html) (c : Ctx)
  | elem (ns : Ns) (name : String) (attrs : List (String × String)) (kids : List T)
  | sole (ns : Ns) (name : String) (attrs : List (String × String)) (h : Html)
  | dyn (ns : Ns) (this : Js) (attrs : List (String × String)) (kids : List T)
  | ifb (test : Js) (a b : List T)

/-- The instance of a node of a template with its DOM nodes. `html a st seg`: the anchor, the state of the effect
    and the children that belong to the place of the tag, the anchor included. `sole`: all children of the
    parent, whoever inserted them. -/
inductive I (V : Type) where
  | text (id : Nat) (s : String)
  | html (a : Nat) (st : St V) (seg : List D)
  | elem (id : Nat) (ns : Ns) (name : String) (attrs : List (String × String)) (kids : List (I V))
  | sole (id : Nat) (ns : Ns) (name : String) (attrs : List (String × String)) (st : St V) (kids : List D)
  | none
  | ifb (b : Bool) (kids : List (I V))

mutual
/-- The DOM nodes of an instance, in document order, as children of the parent of its fragment. -/
def I.dom : I V → List D
  | .text i s => [.text i s]
  | .html _ _ seg => seg
  | .elem i ns n as ks => [.elem i ns n as false (domL ks)]
  | .sole i ns n as _ ks => [.elem i ns n as false ks]
  | .none => []
  | .ifb _ ks => domL ks
def domL : List (I V) → List D
  | [] => []
  | x :: xs => x.dom ++ domL xs
end

/-- The text of a run (markup.expression-tag.stringify). -/
def textOf (ρ : Env V) : List Part → R V String
  | [] => pure ""
  | .text s :: ps => do
    let r ← textOf ρ ps
    pure (s ++ r)
  | .expr e :: ps => do
    let v ← ρ e
    let s ← J.toStr (norm J v)
    let r ← textOf ρ ps
    pure (s ++ r)

/-- The state of an HTML tag before its first run (sec-renderhtmltag step 1). -/
def St.init : St V := ⟨J.empty, []⟩

/-- An element that the template creates is inserted: a `script` element runs. -/
def made (i : Nat) (n : String) (w : W) : W := { w with ran := w.ran ++ if n == "script" then [i] else [] }

mutual
/-- Instantiate a node of a template (sec-instantiatefragment). -/
def mN (ρ : Env V) : T → W → R V (I V × W)
  | .text ps, w => do
    let s ← textOf J ρ ps
    pure (.text w.next s, { w with next := w.next + 1 })
  | .html h c, w => do
    let v ← ρ h.expr
    let r ← runTag J P false c w.next (St.init J) v [.anchor w.next] { w with next := w.next + 1 }
    pure (.html w.next r.1 r.2.1, r.2.2)
  | .elem ns n as ks, w => do
    let r ← mL ρ ks { w with next := w.next + 1 }
    pure (.elem w.next ns n as r.1, made w.next n r.2)
  | .sole ns n as h, w => do
    let v ← ρ h.expr
    let r ← runTag J P true ⟨ns, n⟩ 0 (St.init J) v [] { w with next := w.next + 1 }
    pure (.sole w.next ns n as r.1 r.2.1, made w.next n r.2.2)
  | .dyn ns e as ks, w => do
    let v ← ρ e
    match (if J.truthy v then J.str? v else none) with
    | some t => do
      let r ← mL ρ ks { w with next := w.next + 1 }
      let n := normTag (creationNs ns t) t
      pure (.elem w.next (creationNs ns t) n as r.1, made w.next n r.2)
    | none => pure (.none, w)
  | .ifb e a b, w => do
    let v ← ρ e
    if J.truthy v then do
      let r ← mL ρ a w
      pure (.ifb true r.1, r.2)
    else do
      let r ← mL ρ b w
      pure (.ifb false r.1, r.2)
def mL (ρ : Env V) : List T → W → R V (List (I V) × W)
  | [], w => pure ([], w)
  | t :: ts, w => do
    let x ← mN ρ t w
    let r ← mL ρ ts x.2
    pure (x.1 :: r.1, r.2)
end

mutual
/-- Run the effects of an instance again with the values `ρ`: texts and elements are kept, an HTML tag runs
    `runTag`, and a block or a `svelte:element` keeps its content if its branch or tag is the same. -/
def uN (ρ : Env V) : T → I V → W → R V (I V × W)
  | .text ps, .text i _, w => do
    let s ← textOf J ρ ps
    pure (.text i s, w)
  | .html h c, .html a st seg, w => do
    let v ← ρ h.expr
    let r ← runTag J P false c a st v seg w
    pure (.html a r.1 r.2.1, r.2.2)
  | .elem _ _ _ ks, .elem i ns n as xs, w => do
    let r ← uL ρ ks xs w
    pure (.elem i ns n as r.1, r.2)
  | .sole _ _ _ h, .sole i ns n as st kids, w => do
    let v ← ρ h.expr
    let r ← runTag J P true ⟨ns, n⟩ 0 st v kids w
    pure (.sole i ns n as r.1 r.2.1, r.2.2)
  | .dyn ns e as ks, x, w => do
    let v ← ρ e
    match (if J.truthy v then J.str? v else none), x with
    | some t, .elem i ns' n' as' xs =>
      if n' = normTag (creationNs ns t) t ∧ ns' = creationNs ns t then do
        let r ← uL ρ ks xs w
        pure (.elem i ns' n' as' r.1, r.2)
      else mN J P ρ (.dyn ns e as ks) w
    | _, _ => mN J P ρ (.dyn ns e as ks) w
  | .ifb e a b, .ifb o xs, w => do
    let v ← ρ e
    if J.truthy v = o then do
      let r ← if o then uL ρ a xs w else uL ρ b xs w
      pure (.ifb o r.1, r.2)
    else mN J P ρ (.ifb e a b) w
  | _, _, _ => throw .shape
def uL (ρ : Env V) : List T → List (I V) → W → R V (List (I V) × W)
  | [], [], w => pure ([], w)
  | t :: ts, x :: xs, w => do
    let y ← uN ρ t x w
    let r ← uL ρ ts xs y.2
    pure (y.1 :: r.1, r.2)
  | _, _, _ => throw .shape
end

mutual
/-- Other code sets the children of the element `i`, whose only child is an HTML tag, to `ds` (for example the
    user edits a `contenteditable` element). -/
def I.edit (i : Nat) (ds : List D) : I V → I V
  | .elem j ns n as ks => .elem j ns n as (editL i ds ks)
  | .sole j ns n as st ks => .sole j ns n as st (if j = i then ds else ks)
  | .ifb b ks => .ifb b (editL i ds ks)
  | x => x
def editL (i : Nat) (ds : List D) : List (I V) → List (I V)
  | [] => []
  | x :: xs => x.edit i ds :: editL i ds xs
end

/-! ## The server -/

/-- The server output of a node: `tag mark raw` is an HTML tag with the data of its opening marker; `blk` the
    branch of an if block. -/
inductive N where
  | text (s : String)
  | tag (mark : String) (raw : String)
  | elem (ns : Ns) (name : String) (attrs : List (String × String)) (kids : List N)
  | none
  | blk (b : Bool) (kids : List N)

/-- The marker of an HTML tag (sec-html-tag-hydration, NOTE): in development mode a digest of the value. -/
def markOf (dev : Bool) (H : String → String) (s : String) : String := if dev then H s else ""

mutual
/-- Render a node on the server (sec-html-tag-server; sec-server-rendering). -/
def srvN (dev : Bool) (H : String → String) (ρ : Env V) : T → R V N
  | .text ps => do
    let s ← textOf J ρ ps
    pure (.text s)
  | .html h _ => do
    let v ← ρ h.expr
    let s ← J.toStr (norm J v)
    pure (.tag (markOf dev H s) s)
  | .elem ns n as ks => do
    let r ← srvL dev H ρ ks
    pure (.elem ns n as r)
  | .sole ns n as h => do
    let v ← ρ h.expr
    let s ← J.toStr (norm J v)
    pure (.elem ns n as [.tag (markOf dev H s) s])
  | .dyn ns e as ks => do
    let v ← ρ e
    match (if J.truthy v then J.str? v else none) with
    | some t => do
      let r ← srvL dev H ρ ks
      pure (.elem (creationNs ns t) (normTag (creationNs ns t) t) as r)
    | none => pure .none
  | .ifb e a b => do
    let v ← ρ e
    if J.truthy v then do
      let r ← srvL dev H ρ a
      pure (.blk true r)
    else do
      let r ← srvL dev H ρ b
      pure (.blk false r)
def srvL (dev : Bool) (H : String → String) (ρ : Env V) : List T → R V (List N)
  | [] => pure []
  | t :: ts => do
    let x ← srvN dev H ρ t
    let r ← srvL dev H ρ ts
    pure (x :: r)
end

/-- EscapeHTML (sec-escapehtml) for a text (`attr = false`) or an attribute value. -/
def esc (attr : Bool) (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c = '&' then "&amp;" else if c = '<' then "&lt;" else if attr ∧ c = '"' then "&quot;"
    else String.singleton c)

/-- The start tag of an element. -/
def openTag (n : String) (as : List (String × String)) : String :=
  "<" ++ n ++ String.join (as.map fun a => " " ++ a.1 ++ "=\"" ++ esc true a.2 ++ "\"") ++ ">"

mutual
/-- The HTML text of the server output. The value of an HTML tag stands in it as it is (html-tag.server). -/
def N.out : N → String
  | .text s => esc false s
  | .tag m raw => "<!--" ++ m ++ "-->" ++ raw ++ "<!---->"
  | .elem _ n as ks => openTag n as ++ (if isVoid n.toList && ks.isEmpty then "" else out ks ++ "</" ++ n ++ ">")
  | .none => ""
  | .blk b ks => (if b then "<!--[-->" else "<!--[!-->") ++ out ks ++ "<!--]-->"
def out : List N → String
  | [] => ""
  | n :: ns => n.out ++ out ns
end

/-! ## Hydration -/

/-- The code of the warning of html-tag.hydrate.warning. -/
def changedCode : String := "hydration_html_changed"

/-- An HTML tag claims its server-rendered nodes (sec-html-tag-hydration): `mark` is the data of the marker and
    `raw` the markup between the markers. The nodes are kept, whatever the value of the client is, and the value
    is not parsed. The digest of the value is compared with the marker: only in development mode on the client,
    only when the server wrote one, only for a non-empty String, and not when a comment ignores the warning.
    For an empty client value and a non-empty server value the behavior is implementation-defined; the model
    keeps the nodes and reports nothing. -/
def claimTag (cdev : Bool) (H : String → String) (h : Html) (c : Ctx) (v0 : V) (mark raw : String) (w : W) :
    R V (St V × List D × W × List String) :=
  let v := norm J v0
  let r := setInner P c raw w
  let st : St V := ⟨v, r.1.map D.id⟩
  if J.strictEq v J.empty then .ok (st, r.1, r.2, [])
  else do
    let s ← J.toStr v
    let warns := if cdev && !h.ignored && s != "" && mark != "" && mark != H s then [changedCode] else []
    pure (st, r.1, r.2, warns)

mutual
/-- Hydrate a node over its server output. A block or a `svelte:element` whose server output has another branch
    or tag is created again. -/
def hydN (cdev : Bool) (H : String → String) (ρ : Env V) : T → N → W → R V (I V × W × List String)
  | .text ps, .text _, w => do
    let s ← textOf J ρ ps
    pure (.text w.next s, { w with next := w.next + 1 }, [])
  | .html h c, .tag mark raw, w => do
    let v ← ρ h.expr
    let r ← claimTag J P cdev H h c v mark raw { w with next := w.next + 1 }
    pure (.html w.next r.1 (r.2.1 ++ [.anchor w.next]), r.2.2.1, r.2.2.2)
  | .elem ns n as ks, .elem _ _ _ ns', w => do
    let r ← hydL cdev H ρ ks ns' { w with next := w.next + 1 }
    pure (.elem w.next ns n as r.1, r.2.1, r.2.2)
  | .sole ns n as h, .elem _ _ _ [.tag mark raw], w => do
    let v ← ρ h.expr
    let r ← claimTag J P cdev H h ⟨ns, n⟩ v mark raw { w with next := w.next + 1 }
    pure (.sole w.next ns n as r.1 r.2.1, r.2.2.1, r.2.2.2)
  | .dyn ns e as ks, x, w => do
    let v ← ρ e
    match (if J.truthy v then J.str? v else none), x with
    | some t, .elem ns' n' _ xs =>
      if n' = normTag (creationNs ns t) t ∧ ns' = creationNs ns t then do
        let r ← hydL cdev H ρ ks xs { w with next := w.next + 1 }
        pure (.elem w.next ns' n' as r.1, r.2.1, r.2.2)
      else do
        let r ← mN J P ρ (.dyn ns e as ks) w
        pure (r.1, r.2, [])
    | _, _ => do
      let r ← mN J P ρ (.dyn ns e as ks) w
      pure (r.1, r.2, [])
  | .ifb e a b, .blk o xs, w => do
    let v ← ρ e
    if J.truthy v = o then do
      let r ← if o then hydL cdev H ρ a xs w else hydL cdev H ρ b xs w
      pure (.ifb o r.1, r.2.1, r.2.2)
    else do
      let r ← mN J P ρ (.ifb e a b) w
      pure (r.1, r.2, [])
  | _, _, _ => throw .shape
def hydL (cdev : Bool) (H : String → String) (ρ : Env V) : List T → List N → W → R V (List (I V) × W × List String)
  | [], [], w => pure ([], w, [])
  | t :: ts, x :: xs, w => do
    let y ← hydN cdev H ρ t x w
    let r ← hydL cdev H ρ ts xs y.2.1
    pure (y.1 :: r.1, r.2.1, y.2.2 ++ r.2.2)
  | _, _, _ => throw .shape
end

/-! ## What the specification says that a template shows -/

/-- The String of an HTML tag: nothing for `undefined` and `null` (html-tag.nullish), otherwise ToString of the
    value (html-tag.tostring). -/
def htmlText (ρ : Env V) (h : Html) : R V String := do
  let v ← ρ h.expr
  if J.nullish v then pure "" else J.toStr v

mutual
/-- The nodes that a template shows for the values `ρ`, without states, anchors or previous values: an HTML tag
    shows the nodes of its String, parsed in the context of its place. -/
def viewN (ρ : Env V) : T → R V (List F)
  | .text ps => do
    let s ← textOf J ρ ps
    pure [.text s]
  | .html h c => do
    let s ← htmlText J ρ h
    pure (P c s)
  | .elem ns n as ks => do
    let r ← viewL ρ ks
    pure [.elem ns n as r]
  | .sole ns n as h => do
    let s ← htmlText J ρ h
    pure [.elem ns n as (P ⟨ns, n⟩ s)]
  | .dyn ns e as ks => do
    let v ← ρ e
    match (if J.truthy v then J.str? v else none) with
    | some t => do
      let r ← viewL ρ ks
      pure [.elem (creationNs ns t) (normTag (creationNs ns t) t) as r]
    | none => pure []
  | .ifb e a b => do
    let v ← ρ e
    if J.truthy v then viewL ρ a else viewL ρ b
def viewL (ρ : Env V) : List T → R V (List F)
  | [] => pure []
  | t :: ts => do
    let a ← viewN ρ t
    let r ← viewL ρ ts
    pure (a ++ r)
end

/-- What is known of the oracles. ToString of a value that is strictly equal to `""` is `""`, and the parser gives
    no node for `""`. -/
structure Laws (J : JS V) (P : Parser) : Prop where
  empty : J.toStr J.empty = .ok ""
  eqEmpty : ∀ v, J.strictEq v J.empty = true → J.toStr v = .ok ""
  parse : ∀ c, P c "" = []

/-- Strictly equal values have the same String. This excludes an object whose `toString` changes its answer; no
    theorem about a tag whose value does not change needs it. -/
def Stable (J : JS V) : Prop := ∀ v w, J.strictEq v w = true → J.toStr v = J.toStr w

end

end SvelteSSR.Pkg10TemplateTags13
