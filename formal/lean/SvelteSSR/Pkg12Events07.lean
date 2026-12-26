/-
  Annex D.7 (SvelteSSR), work package 12-events-07: events on the server and at hydration
  (sec-event-attributes-server, sec-event-spread-server, sec-event-replay).

  * **The server** (`esrv`). A template (`ENode`) has start tags as they are written (`EItem`): any
    attribute, whether it is an event attribute or not (`isEventAttr`), `class`, `style` and their
    directives, spread attributes, bindings, `use:` directives and attach tags, in every construct of
    the server model of 11-bindings-04. `lowerEl` is what the compiler makes of a start tag: an event
    attribute, a `use:` directive and an attach tag give no attribute, and a load/error element that
    may receive load events gets the recording attributes of its replayed types. Their text is a choice
    of the implementation (`Recorder`), which may depend on the element and may be "none". `esrv`
    renders the result with `bssr`.
  * **Hydration of an element** (`hydEl`). The attribute model of 18-ssr-hydration-05 with the items
    that matter for the replay (`HItem`): the server gives `srvEl` and the recording attributes;
    hydration removes these and applies the attributes of the client.
  * The replay itself is `rRun` (`SvelteRender/BindEventsIntReplay.lean`); its replayed types are
    computed by the same function `replayed` from the start tag.

  Theorems: `Pkg12Events07Server.lean` (event.server.omitted, event.spread.server),
  `Pkg12Events07Output.lean` (event.replay.server), `Pkg12Events07Hydrate.lean`
  (event.replay.attributes-removed), `Pkg12Events07Replay.lean` (event.replay.disconnected).
-/
import SvelteSSR.Pkg11Bindings04Reach
import SvelteSSR.Pkg18SsrHydration05Attrs
import SvelteRender.BindEventsIntReplay
import SvelteRender.Pkg12Events03Dom

namespace SvelteSSR.Pkg12Events07

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteRender.Pkg12Events02 (startsWithOn)
open SvelteRender.BindEventsInt (loadErrorTags replayedTypes)

variable {V : Type}

/-! ## Load/error elements -/

/-- What an item of a start tag means for the replay of `load` and `error` events (sec-event-replay): an
    event attribute with its name, a spread attribute, a `use:` directive, or something else. -/
inductive Mark where
  | event (name : String)
  | spread
  | use
  | other
deriving Repr, DecidableEq

/-- The replayed types of a regular element (sec-event-replay), from the items of its start tag. -/
def replayed (tag : String) (ms : List Mark) : List String :=
  replayedTypes tag (ms.contains (.event "onload")) (ms.contains (.event "onerror")) (ms.contains .spread)
    (ms.contains .use)

/-- The element is a load/error element that **may receive load events** (sec-event-replay): one of the
    nine names, and an event attribute named exactly `onload` or `onerror`, a spread attribute or a
    `use:` directive. -/
def MayReceive (tag : String) (ms : List Mark) : Prop :=
  tag ∈ ["body", "embed", "iframe", "img", "link", "object", "script", "style", "track"] ∧
    (.event "onload" ∈ ms ∨ .event "onerror" ∈ ms ∨ .spread ∈ ms ∨ .use ∈ ms)

/-! ## Start tags as they are written -/

/-- An item of a start tag. `attr` is every attribute that is written with a name, except `class` and
    `style`: `isEventAttr` decides whether it is an event attribute. -/
inductive EItem where
  | attr (name : String) (v : AVal)
  | classAttr (v : AVal) (clsx : Bool)
  | styleAttr (v : AVal)
  | classDir (name : String) (e : Js)
  | styleDir (name : String) (v : AVal) (important : Bool)
  | spread (e : Js)
  | bind (name : String) (b : BExpr)
  | use (name : String) (arg : Option Js)
  | attach (e : Js)
deriving Repr, BEq, Inhabited

/-- IsEventAttribute (sec-iseventattribute): the name starts with `on`, case-sensitively, and the value is a
    single expression. -/
def isEventAttr (name : String) (v : AVal) : Bool :=
  startsWithOn name && match v with
    | .expr _ => true
    | _ => false

/-- What an item means for the replay. -/
def EItem.mark : EItem → Mark
  | .attr n v => if isEventAttr n v then .event n else .other
  | .spread _ => .spread
  | .use _ _ => .use
  | _ => .other

/-- What an item gives to the server output: an event attribute stays in the start tag as an item that is
    neither evaluated nor serialized; a `use:` directive and an attach tag give nothing (use.server,
    attach.server). -/
def lowerItem : EItem → List BItem
  | .attr n v => match isEventAttr n v, v with
    | true, .expr e => [.plain (.event n e)]
    | _, _ => [.plain (.attr n v)]
  | .classAttr v c => [.plain (.classAttr v c)]
  | .styleAttr v => [.plain (.styleAttr v)]
  | .classDir n e => [.plain (.classDir n e)]
  | .styleDir n v i => [.plain (.styleDir n v i)]
  | .spread e => [.spread e]
  | .bind n b => [.bind n b]
  | .use _ _ => []
  | .attach _ => []

/-- What an implementation writes to record the events of a type before hydration (event.replay.server:
    implementation-defined): the text of the attribute named `on` and the type, for the element with this
    name and with items of these kinds, or none. -/
abbrev Recorder := String → List Mark → String → Option String

/-- The recorder that records nothing. -/
def noRec : Recorder := fun _ _ _ => none

/-- The recording attributes of a regular element: name and text. -/
def recs (R : Recorder) (tag : String) (is : List EItem) : List (String × String) :=
  (replayed tag (is.map EItem.mark)).filterMap fun t => (R tag (is.map EItem.mark) t).map fun s => ("on" ++ t, s)

/-- A recording attribute as an item. -/
def recItem (a : String × String) : BItem := .plain (.attr a.1 (.text a.2))

/-- What the compiler makes of a start tag. `tag` is the name of a regular element; a `svelte:element`
    (none) is never a load/error element. -/
def lowerEl (R : Recorder) (tag : Option String) (is : List EItem) : List BItem :=
  is.flatMap lowerItem ++ match tag with
    | some t => (recs R t is).map recItem
    | none => []

/-! ## Templates -/

/-- A node of a template: `BNode` with the start tags of this file. -/
inductive ENode where
  | text (parts : List TPart)
  | html (e : Js)
  | element (ns : Ns) (tag : String) (items : List EItem) (children : List ENode)
  | dynamic (ns : Ns) (tag : Js) (items : List EItem) (children : List ENode)
  | ifb (test : Js) (cons : List ENode) (alt : List ENode)
  | each (coll : Js) (ctx : Option Js) (index : Option String) (body : List ENode) (fallback : List ENode)
  | key (body : List ENode)
  | await (e : Js) (pending : List ENode) (thenPat : Option Js) (thenBody : List ENode)
  | snippet (name : String) (sid : Nat)
  | constTag (pat : Js) (init : Js)
  | render (callee : String) (args : List Js) (optional : Bool)
  | comp (name : String) (props : List (String × AVal)) (snippets : List (String × Nat)) (this : Option BExpr)
  | boundary (failed : Option Nat) (children : List ENode)
deriving Repr, Inhabited

/-- A snippet block. -/
structure ESnip where
  params : Option Js
  body : List ENode
  group : List (String × Nat)

/-- A component. -/
structure EComp where
  props : List (String × Option Js)
  body : List ENode

/-- A program: its snippets and its components. -/
structure EProg where
  snippets : List (Nat × ESnip)
  comps : List (String × EComp)

/-- A treatment of start tags: from the name of a regular element (none for a `svelte:element`) and the
    items to the items of the server model. -/
abbrev Low := Option String → List EItem → List BItem

mutual
/-- The node with every start tag in it treated by `f`. -/
def lowerN (f : Low) : ENode → BNode
  | .text ps => .text ps
  | .html e => .html e
  | .element ns tag is cs => .element ns tag (f (some tag) is) (lowerL f cs)
  | .dynamic ns te is cs => .dynamic ns te (f none is) (lowerL f cs)
  | .ifb t c a => .ifb t (lowerL f c) (lowerL f a)
  | .each e x i b fb => .each e x i (lowerL f b) (lowerL f fb)
  | .key b => .key (lowerL f b)
  | .await e p tp t => .await e (lowerL f p) tp (lowerL f t)
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag p i
  | .render c as o => .render c as o
  | .comp n ps ss th => .comp n ps ss th
  | .boundary fl cs => .boundary fl (lowerL f cs)
/-- `lowerN` of each node. -/
def lowerL (f : Low) : List ENode → List BNode
  | [] => []
  | n :: ns => lowerN f n :: lowerL f ns
end

/-- `lowerN` of the bodies of a program. -/
def lowerP (f : Low) (P : EProg) : BProg :=
  ⟨P.snippets.map fun s => (s.1, ⟨s.2.params, lowerL f s.2.body, s.2.group⟩),
   P.comps.map fun c => (c.1, ⟨c.2.props, lowerL f c.2.body⟩)⟩

/-- **Server rendering** of a component whose template is `ns` (sec-rendercomponent): the `body` and the
    `head` or the exception, and the calls of getters. -/
def esrv (R : Recorder) (P : EProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    M V (Str × Str) :=
  bssr (lowerP (lowerEl R) P) S Mk fuel sc (lowerL (lowerEl R) ns)

mutual
/-- The template with every start tag changed by `g`. -/
def mapE (g : List EItem → List EItem) : ENode → ENode
  | .element ns tag is cs => .element ns tag (g is) (mapEL g cs)
  | .dynamic ns te is cs => .dynamic ns te (g is) (mapEL g cs)
  | .ifb t c a => .ifb t (mapEL g c) (mapEL g a)
  | .each e x i b fb => .each e x i (mapEL g b) (mapEL g fb)
  | .key b => .key (mapEL g b)
  | .await e p tp t => .await e (mapEL g p) tp (mapEL g t)
  | .boundary fl cs => .boundary fl (mapEL g cs)
  | .text ps => .text ps
  | .html e => .html e
  | .snippet n s => .snippet n s
  | .constTag p i => .constTag p i
  | .render c as o => .render c as o
  | .comp n ps ss th => .comp n ps ss th
/-- `mapE` of each node. -/
def mapEL (g : List EItem → List EItem) : List ENode → List ENode
  | [] => []
  | n :: ns => mapE g n :: mapEL g ns
end

/-- `mapE` of the bodies of a program. -/
def mapEP (g : List EItem → List EItem) (P : EProg) : EProg :=
  ⟨P.snippets.map fun s => (s.1, { s.2 with body := mapEL g s.2.body }),
   P.comps.map fun c => (c.1, { c.2 with body := mapEL g c.2.body })⟩

/-! ## Names of event handlers -/

/-- Whether a key is an event handler name for the server (event.spread.server): ASCII-lowercased it starts
    with `on`, and it has more than two code points. -/
def handlerName (k : String) : Bool := k.toLower.startsWith "on" && k.length > 2

/-! ## Hydration of one element -/

open SvelteSSR.Pkg18SsrHydration05 (Attr Env ElSt Warn applyAll srvEl removeAttr hasSpread)

/-- An item of a start tag, with the attributes and the values of 18-ssr-hydration-05: an attribute that is
    not an event attribute or a spread attribute, an event attribute with its name, a `use:` directive, or
    an attach tag. -/
inductive HItem where
  | attr (a : Attr)
  | event (name : String)
  | use
  | attach
deriving Repr, DecidableEq

/-- What an item means for the replay. -/
def HItem.mark : HItem → Mark
  | .attr (.spread _) => .spread
  | .attr _ => .other
  | .event n => .event n
  | .use => .use
  | .attach => .other

/-- ASCII lowercase of a name: attribute names of HTML elements (DOM, setAttribute; HTML parser). -/
def lowKey (k : Str) : Str := k.map Char.toLower

/-- An attribute with its name in lowercase. -/
def lowAttr : Attr → Attr
  | .stat k s => .stat (lowKey k) s
  | .dyn k e => .dyn (lowKey k) e
  | .spread n => .spread n

/-- The attributes of a start tag that are not event attributes, in source order. A `class` or `style`
    attribute with `class:` or `style:` directives is one attribute whose value is the merged String. -/
def written : List HItem → List Attr
  | [] => []
  | .attr a :: is => lowAttr a :: written is
  | _ :: is => written is

/-- Is the attribute a static attribute. -/
def isStat : Attr → Bool
  | .stat _ _ => true
  | _ => false

/-- The attributes of a start tag that are not event attributes, in the order in which they apply: that of
    the source if there is a spread attribute (attr.spread.merge); otherwise the static attributes are those
    of the element that is created, and the others are applied to it (sec-attribute-runtime). The order
    matters only for names that differ in case, such as `title={x} TITLE="s"`. -/
def ordinary (is : List HItem) : List Attr :=
  if hasSpread (written is) then written is
  else (written is).filter isStat ++ (written is).filter fun a => !isStat a

/-- Whether a property of a spread object is set as an attribute neither by the server nor by the client
    because of its name: an event handler name (event.spread.server, event.spread.handler,
    event.spread.other-case), or `on` (what the server does with it is implementation-defined). -/
def notSet (k : Str) : Bool := handlerName (String.ofList k) || k == "on".toList

/-- The values with the spread objects as attributes are made of them. -/
def view (ρ : Env) : Env :=
  { ρ with obj := fun n => ((ρ.obj n).filter fun a => !notSet a.1).map fun a => (lowKey a.1, a.2) }

/-- The name of a recording attribute. -/
def recName (t : String) : Str := ("on" ++ t).toList

/-- The recording attributes of an element in the server output, for the texts `R`. -/
def recAttrs (R : String → Option Str) (tag : String) (is : List HItem) : List (Str × Str) :=
  (replayed tag (is.map HItem.mark)).filterMap fun t => (R t).map fun s => (recName t, s)

/-- The element as parsing the server output gives it (sec-event-replay-server): the attributes that the
    server renders with the values `σ`, and the recording attributes. -/
def serverEl (R : String → Option Str) (σ : Env) (tag : String) (is : List HItem) : ElSt :=
  let st := srvEl (view σ) tag.toList (ordinary is)
  { st with attrs := st.attrs ++ recAttrs R tag is }

/-- Step 1 of the hydration of a load/error element that may receive load events
    (sec-event-replay-hydration): the attributes `onload` and `onerror` are removed. -/
def unrecord (tag : String) (is : List HItem) (st : ElSt) : ElSt :=
  if (replayed tag (is.map HItem.mark)).isEmpty then st
  else { st with attrs := removeAttr (removeAttr st.attrs (recName "load")) (recName "error") }

/-- The element after its hydration with the values `ρ`, and the warnings. -/
def hydEl (dev : Bool) (ρ : Env) (tag : String) (is : List HItem) (st : ElSt) : ElSt × List Warn :=
  applyAll true dev (view ρ) tag.toList (ordinary is) (unrecord tag is st)

/-- The element that client rendering creates with the values `ρ`. -/
def clientEl (dev : Bool) (ρ : Env) (tag : String) (is : List HItem) : ElSt :=
  (applyAll false dev (view ρ) tag.toList (ordinary is) {}).1

/-- A **conflicting** start tag (sec-event-replay): an attribute that is not an event attribute whose name is
    an ASCII case-insensitive match for `onload` or `onerror`. Written exactly so, with a value that is not
    an expression, it is an early error (event.early.invalid-handler). -/
def Conflicting (is : List HItem) : Prop :=
  ∃ a ∈ ordinary is, (∃ s, a = .stat (recName "load") s ∨ a = .stat (recName "error") s) ∨
    ∃ e, a = .dyn (recName "load") e ∨ a = .dyn (recName "error") e

end SvelteSSR.Pkg12Events07
