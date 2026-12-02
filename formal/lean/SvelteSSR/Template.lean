/-
  Annex D.7 (SvelteSSR): the template subset, the evaluation oracle, and server and client
  rendering (sec-annex-d-ssr-render).

  The model renders a subset of the template (`T`): text runs, regular elements with static,
  expression and event attributes, `{#if}`, `{#each}` without key, and `{#key}`. Rendering is
  split in two: `evalList` evaluates the expressions of a template in document order with the
  oracle and gives an **evaluated tree** (`R`), then `domList` builds the DOM that the client
  mounts (sec-instantiatefragment) and `srvList` the nodes of the server output
  (sec-ssr-construct-output), with the hydration markers of the model (sec-annex-d-ssr-markers).
  On the server the handlers of event attributes are not evaluated (event.server.omitted).
-/
import SvelteSSR.RoundTrip

namespace SvelteSSR

open SvelteCore

/-! ## The template subset -/

/-- A part of a text run or of an attribute value with several chunks: a text (its decoded
    value) or an expression (sec-evaluatetextrun, sec-evaluateattributevalue). -/
inductive Part where
  | text (s : String)
  | expr (e : Js)
deriving Repr, BEq, Inhabited

/-- The value of an attribute (sec-attributes-syntax, sec-evaluateattributevalue): no value
    (**true**), a text-only value, a single expression, or several chunks. -/
inductive AttrV where
  | bool
  | text (s : String)
  | expr (e : Js)
  | concat (parts : List Part)
deriving Repr, BEq, Inhabited

/-- An attribute of an element of the subset: an attribute (with its name as written), or an
    event attribute (sec-iseventattribute) with its handler expression. -/
inductive TAttr where
  | attr (name : String) (value : AttrV)
  | event (name : String) (handler : Js)
deriving Repr, BEq, Inhabited

/-- A node of the template subset (sec-annex-d-ssr-render): a text run (the maximal sequence of
    text nodes and expression tags of sec-expression-tag-runtime), a regular element
    (sec-elements), an if block whose `else if` chain is nested in the alternate
    (sec-if-block), an each block without key (sec-each-block) with its context pattern, index
    name, body and `{:else}` fragment, or a key block (sec-key-block). -/
inductive T where
  | run (parts : List Part)
  | element (name : String) (attrs : List TAttr) (children : List T)
  | ifB (test : Js) (consequent : List T) (alternate : List T)
  | each (collection : Js) (context : Option Js) (index : Option String) (body : List T)
      (fallback : List T)
  | key (expr : Js) (body : List T)
deriving Inhabited

/-! ## The oracle -/

/-- The JavaScript oracle of the rendering model (sec-annex-d-ssr-render): a value domain `V`
    and a scope type `S`, with Evaluate of an expression fragment in a scope (the `?` of
    sec-algorithm-completions is the error of `Except`), ToString, ToBoolean, the test for
    undefined and null, the list of the items of an each block's collection
    (CreateListFromArrayLike or iteration, sec-each-block), and the scope of an item, with the
    context pattern bound to the item (BindingInitialization) and the index name bound to the
    index. It is the restriction of `SvelteCore.JsOracle` to evaluation without side effects
    observable by the template (sec-annex-d-ssr-simplifications). -/
structure SsrOracle (V S : Type) where
  eval : S → Js → Except V V
  toStr : V → Except V String
  toBoolean : V → Bool
  isNullish : V → Bool
  iterate : V → Except V (List V)
  bindItem : S → Option Js → Option String → V → Nat → Except V S

/-- An oracle whose ToString never yields U+0000: the condition under which server rendering
    can express every text (sec-annex-d-ssr-simplifications). -/
def SsrOracle.NoNul {V S : Type} (O : SsrOracle V S) : Prop :=
  ∀ v s, O.toStr v = .ok s → noNul s.toList = true

/-! ## Evaluated trees -/

/-- An evaluated node (sec-annex-d-ssr-render): the value of a text run, an element with its
    local name (ASCII-lowercased, markup.element.lowercase), its attributes (not event
    attributes) in source order with their values, `none` for an attribute that is absent
    (attr.runtime.nullish-removed, attr.runtime.boolean), its listeners and its children, or a
    block with the marker of what it rendered and the content of each of its items (one item for
    if and key blocks and for the `{:else}` of an each block). Absent attributes are kept because
    hydration removes them from the claimed element (hydrate.attribute.repair). -/
inductive R (Lst : Type) where
  | text (s : Str)
  | element (name : Str) (attrs : List (Str × Option Str)) (listeners : List Lst)
      (children : List (R Lst))
  | block (marker : Str) (items : List (List (R Lst)))

/-- The present attributes of an evaluated element, in order, with their values
    (attr.runtime.nullish-removed, attr.server.nullish, attr.server.boolean). -/
def presentAttrs : List (Str × Option Str) → List (Str × Str)
  | [] => []
  | (k, some s) :: as => (k, s) :: presentAttrs as
  | (_, none) :: as => presentAttrs as

/-- Whether an evaluated node is a text (sec-expression-tag-runtime). -/
def R.isText {Lst : Type} : R Lst → Bool
  | .text _ => true
  | _ => false

/-! ## Hydration markers of the model -/

/-- `[`: the start of the root and of an each or key block that rendered items
    (sec-annex-d-ssr-markers). -/
def openM : Str := ['[']
/-- `[0`: an if block that rendered its consequent (sec-annex-d-ssr-markers). -/
def if0M : Str := ['[', '0']
/-- `[1`: an if block that rendered its alternate (sec-annex-d-ssr-markers). -/
def if1M : Str := ['[', '1']
/-- `[!`: an each block that rendered its `{:else}` fragment (sec-annex-d-ssr-markers). -/
def elseM : Str := ['[', '!']
/-- `|`: the end of an item of a block (sec-annex-d-ssr-markers). -/
def sepM : Str := ['|']
/-- `]`: the end of the root or of a block (sec-annex-d-ssr-markers). -/
def closeM : Str := [']']

/-! ## Evaluation -/

section Eval

variable {V S : Type} (O : SsrOracle V S)

/-- StringifyTextValue (sec-stringifytextvalue): the empty string for undefined and null,
    ToString otherwise. -/
def stringify (v : V) : Except V Str :=
  if O.isNullish v then .ok [] else (fun s => s.toList) <$> O.toStr v

/-- EvaluateTextRun (sec-evaluatetextrun), also the value of an attribute with several chunks
    (sec-evaluateattributevalue steps 4-6). -/
def evalRun (σ : S) : List Part → Except V Str
  | [] => .ok []
  | .text s :: ps => do
    let r ← evalRun σ ps
    pure (s.toList ++ r)
  | .expr e :: ps => do
    let v ← O.eval σ e
    let a ← stringify O v
    let r ← evalRun σ ps
    pure (a ++ r)

/-- The value of an attribute named `name` (lowercased), or none when the attribute is absent:
    EvaluateAttributeValue (sec-evaluateattributevalue) followed by ApplyAttribute on the client
    (sec-applyattribute) and SerializeAttribute on the server (sec-serializeattribute). The two
    agree, and this function gives their result, for the attributes that `attrSem` admits
    (sec-annex-d-ssr-render); for others it is the model's own choice, and `tadmList` rejects
    the template. A static value is the text, or the empty String for a value without `=`
    (attr.runtime.static); a boolean attribute name with a value that is not text-only is
    present, with the empty value, if and only if the value is truthy (attr.runtime.boolean,
    attr.server.boolean); undefined and null are absent (attr.runtime.nullish-removed,
    attr.server.nullish); any other value is converted with ToString (attr.runtime.stringified,
    attr.eval.concatenation). -/
def attrValue (σ : S) (name : Str) : AttrV → Except V (Option Str)
  | .bool => .ok (some [])
  | .text s => .ok (some s.toList)
  | .expr e => do
    let v ← O.eval σ e
    if isBooleanAttr name then pure (if O.toBoolean v then some [] else none)
    else if O.isNullish v then pure none
    else do
      let s ← O.toStr v
      pure (some s.toList)
  | .concat ps => do
    let s ← evalRun O σ ps
    if isBooleanAttr name then pure (if s.isEmpty then none else some []) else pure (some s)

/-- The attributes of an element, in source order, with their lowercased names
    (attr.runtime.case, attr.server.serialize) and their values (`attrValue`; `none` when the
    attribute is absent); event attributes are not attributes
    (attr.runtime.event-not-attribute). -/
def evalAttrs (σ : S) : List TAttr → Except V (List (Str × Option Str))
  | [] => .ok []
  | .event _ _ :: as => evalAttrs σ as
  | .attr n v :: as => do
    let nm := lowerS n.toList
    let o ← attrValue O σ nm v
    let rest ← evalAttrs σ as
    pure ((nm, o) :: rest)

/-- EventAttributeTarget (sec-eventattributetarget): the event type and whether the listener is
    a capture listener. -/
def eventTarget (name : String) : String × Bool :=
  let ty := name.toList.drop 2
  if "capture".toList.isSuffixOf ty && ty != "gotpointercapture".toList &&
      ty != "lostpointercapture".toList
  then (String.ofList (ty.take (ty.length - 7)), true)
  else (String.ofList ty, false)

/-- The listeners of the event attributes of an element, in source order
    (sec-event-attributes-client). -/
def evalListeners (σ : S) : List TAttr → Except V (List (Listener V))
  | [] => .ok []
  | .attr _ _ :: as => evalListeners σ as
  | .event n h :: as => do
    let v ← O.eval σ h
    let rest ← evalListeners σ as
    let (ty, cap) := eventTarget n
    pure (⟨ty, cap, v⟩ :: rest)

/-- The listeners of an element: evaluated on the client, none on the server
    (event.server.omitted). -/
def listenersOf (cl : Bool) (σ : S) (as : List TAttr) : Except V (List (Listener V)) :=
  if cl then evalListeners O σ as else .ok []

/-- The items of the collection of an each block (sec-each-block-runtime): none for undefined
    and null (each.collection.nullish), the oracle's `iterate` otherwise (each.collection.array,
    each.collection.iterable, each.collection.array-like, each.collection.other). -/
def collectionItems (v : V) : Except V (List V) :=
  if O.isNullish v then .ok [] else O.iterate v

/-- The items of an each block: for each item of the collection, the content of the body
    evaluated (by `f`) in the scope of the item (sec-each-block). -/
def evalEach {Lst : Type} (f : S → Except V (List (R Lst))) (σ : S) (ctx : Option Js)
    (idx : Option String) : List V → Nat → Except V (List (List (R Lst)))
  | [], _ => .ok []
  | x :: xs, i => do
    let σ' ← O.bindItem σ ctx idx x i
    let k ← f σ'
    let ks ← evalEach f σ ctx idx xs (i + 1)
    pure (k :: ks)

mutual
/-- The evaluated node of a template node in scope `σ` (sec-annex-d-ssr-render). `cl` is true
    on the client, where the handlers of event attributes are evaluated
    (sec-event-attributes-client), and false on the server, where they are not
    (event.server.omitted). The blocks select their branch as in sec-if-block-runtime,
    sec-each-block-runtime and sec-key-block-runtime; an each block whose collection is
    undefined or null has no items (each.collection.nullish). -/
def evalNode (cl : Bool) (σ : S) : T → Except V (R (Listener V))
  | .run ps => do
    let s ← evalRun O σ ps
    pure (.text s)
  | .element n as cs => do
    let nm := lowerS n.toList
    let attrs ← evalAttrs O σ as
    let ls ← listenersOf O cl σ as
    let kids ← evalList cl σ cs
    pure (.element nm attrs ls kids)
  | .ifB t c a => do
    let v ← O.eval σ t
    if O.toBoolean v then do
      let k ← evalList cl σ c
      pure (.block if0M [k])
    else do
      let k ← evalList cl σ a
      pure (.block if1M [k])
  | .each e ctx idx body fb => do
    let v ← O.eval σ e
    let xs ← collectionItems O v
    if xs.isEmpty then do
      let k ← evalList cl σ fb
      pure (.block elseM [k])
    else do
      let items ← evalEach O (fun σ' => evalList cl σ' body) σ ctx idx xs 0
      pure (.block openM items)
  | .key e body => do
    let _ ← O.eval σ e
    let k ← evalList cl σ body
    pure (.block openM [k])

/-- The evaluated nodes of a fragment, in document order (sec-instantiatefragment,
    sec-ssr-construct-output). -/
def evalList (cl : Bool) (σ : S) : List T → Except V (List (R (Listener V)))
  | [] => .ok []
  | t :: ts => do
    let r ← evalNode cl σ t
    let rs ← evalList cl σ ts
    pure (r :: rs)
end

end Eval

/-! ## Server and client trees -/

mutual
/-- The nodes of the server output of an evaluated node (sec-annex-d-ssr-render): a text run as
    a text node, omitted when it is empty, an element without listeners, and a block as its
    marker, the content of each item followed by `|`, and `]` (sec-annex-d-ssr-markers). -/
def srvNode {L L' : Type} : R L → List (DNode L')
  | .text s => if s.isEmpty then [] else [.text s]
  | .element n as _ cs => [.element n (presentAttrs as) [] (srvList cs)]
  | .block m items => .comment m :: srvItems items ++ [.comment closeM]

/-- The server output of a list of evaluated nodes, in document order (sec-ssr-construct-output,
    sec-annex-d-ssr-markers). -/
def srvList {L L' : Type} : List (R L) → List (DNode L')
  | [] => []
  | r :: rs => srvNode r ++ srvList rs

/-- The server output of the items of a block: each item followed by the marker `|`
    (sec-annex-d-ssr-markers, sec-hydration-markers). -/
def srvItems {L L' : Type} : List (List (R L)) → List (DNode L')
  | [] => []
  | it :: its => srvList it ++ .comment sepM :: srvItems its
end

mutual
/-- The DOM that the client creates for an evaluated node (sec-instantiatefragment): a text run
    is one `Text` node (text.runtime.node, markup.expression-tag.stringify), an element has its
    attributes, its listeners and its children (markup.element.create), a block is the content
    of its items. The anchors of blocks are not modelled (sec-annex-d-ssr-simplifications). -/
def domNode {L : Type} : R L → List (DNode L)
  | .text s => [.text s]
  | .element n as ls cs => [.element n (presentAttrs as) ls (domList cs)]
  | .block _ items => domItems items

/-- The DOM of a list of evaluated nodes, in document order (sec-instantiatefragment). -/
def domList {L : Type} : List (R L) → List (DNode L)
  | [] => []
  | r :: rs => domNode r ++ domList rs

/-- The DOM of the items of a block, in order (sec-if-block-runtime, sec-each-block-runtime,
    sec-key-block-runtime). -/
def domItems {L : Type} : List (List (R L)) → List (DNode L)
  | [] => []
  | it :: its => domList it ++ domItems its
end

section Render

variable {V S : Type} (O : SsrOracle V S)

/-- The nodes of the `body` of the server output of a fragment (sec-ssr-output,
    sec-annex-d-ssr-markers): the root markers around the server output of the fragment. -/
def ssrTree (σ : S) (ts : List T) : Except V (List (DNode (Listener V))) := do
  let rs ← evalList O false σ ts
  pure (.comment openM :: srvList rs ++ [.comment closeM])

/-- Server rendering of a fragment (sec-rendercomponent, ssr.output.body): the HTML text of
    `ssrTree`. -/
def ssrBody (σ : S) (ts : List T) : Except V Str := do
  let ns ← ssrTree O σ ts
  pure (serList ns)

/-- Client rendering of a fragment (sec-instantiatefragment, sec-term-mount): the DOM nodes
    inserted into the target. -/
def mount (σ : S) (ts : List T) : Except V (List (DNode (Listener V))) := do
  let rs ← evalList O true σ ts
  pure (domList rs)

end Render

/-! ## Admissible templates -/

/-- The parts of a run or attribute value have no U+0000 in their texts (sec-annex-d-ssr-render). -/
def partsOK (ps : List Part) : Bool :=
  ps.all (fun p => match p with
    | .text s => noNul s.toList
    | .expr _ => true)

/-- A value whose static text has no U+0000 (sec-annex-d-ssr-render). -/
def attrVOK : AttrV → Bool
  | .bool => true
  | .text s => noNul s.toList
  | .expr _ => true
  | .concat ps => partsOK ps

/-- The lowercased names of the attributes (not event attributes) of an element (sec-annex-d-ssr-render). -/
def staticNames (as : List TAttr) : List Str :=
  as.filterMap (fun a => match a with
    | .attr n _ => some (lowerS n.toList)
    | .event _ _ => none)

/-- An attribute whose specified semantics `attrValue` gives (sec-annex-d-ssr-render), on a
    custom element (`custom`) or on another element of the HTML namespace:

    * its lowercased name is a name of the subset (`plainAttrName`);
    * on an element that is not a custom element, a value without `=` is only admitted for a
      boolean attribute name (for another name, step 6 of SerializeAttribute would write the
      String `true`, sec-serializeattribute, while the client sets the empty String,
      attr.runtime.static), and a text-only value of a boolean attribute name only when it is
      empty (for a non-empty text, step 5 of SerializeAttribute writes the empty value, while
      the client sets the text, attr.runtime.static);
    * on a custom element, only a text-only value, with a name written in lowercase that is not
      a boolean attribute name: the client then sets the attribute to the text
      (sec-setcustomelementdata step 7, ce.data.undefined-primitive; the name is used as written,
      sec-custom-element-data-client), and the server serializes it as text
      (sec-serializeattribute). Other values are applied through properties or converted
      differently (ce.data.undefined-object, ce.data.undefined-primitive). -/
def attrSem (custom : Bool) (n : String) (v : AttrV) : Bool :=
  let nm := lowerS n.toList
  plainAttrName nm &&
    (if custom then
      n.toList == nm && !isBooleanAttr nm && (match v with | .text _ => true | _ => false)
    else match v with
      | .bool => isBooleanAttr nm
      | .text s => !isBooleanAttr nm || s.isEmpty
      | _ => true)

/-- The attributes of an admissible element (sec-annex-d-ssr-render): valid, pairwise distinct
    lowercased names, values without U+0000, and attributes whose semantics `attrValue` gives
    (`attrSem`). -/
def attrsAdm (custom : Bool) (as : List TAttr) : Bool :=
  (staticNames as).all attrNameOK && decide (staticNames as).Nodup &&
    as.all (fun a => match a with
      | .attr _ v => attrVOK v
      | .event _ _ => true) &&
    as.all (fun a => match a with
      | .attr n v => attrSem custom n v
      | .event _ _ => true)

/-- Is the node a text run (sec-expression-tag-runtime). -/
def T.isRun : T → Bool
  | .run _ => true
  | _ => false

/-- Whether a fragment starts with a text run (sec-expression-tag-runtime). -/
def headIsRun : List T → Bool
  | t :: _ => t.isRun
  | [] => false

/-- The content of an admissible raw text element: nothing, or one static text that `rawOK`
    admits (sec-annex-d-ssr-render). -/
def rawT : List T → Bool
  | [] => true
  | [.run []] => true
  | [.run [.text s]] => s.isEmpty || rawOK s.toList
  | _ => false

mutual
/-- An admissible template node (sec-annex-d-ssr-render): runs and attribute values without
    U+0000 in their static text, elements whose name is written in lowercase (so that the
    case-sensitive comparisons of markup.void.case-sensitive and sec-raw-text-elements agree with
    the lowercased local name, markup.element.lowercase) and admitted (`safeName`), admissible
    attributes (`attrsAdm`), no content for void elements, a static text for raw text elements,
    and admissible fragments. -/
def tadmNode : T → Bool
  | .run ps => partsOK ps
  | .element n as cs =>
    nameOK n.toList && safeName (lowerS n.toList) && attrsAdm (isCustomName (lowerS n.toList)) as &&
      (if isVoid (lowerS n.toList) then cs.isEmpty
       else if isRaw (lowerS n.toList) then rawT cs else tadmList cs)
  | .ifB _ c a => tadmList c && tadmList a
  | .each _ _ _ b f => tadmList b && tadmList f
  | .key _ b => tadmList b

/-- An admissible fragment: admissible nodes, and no two adjacent text runs (a text run is
    maximal, sec-expression-tag-runtime). -/
def tadmList : List T → Bool
  | [] => true
  | t :: ts => tadmNode t && tadmList ts && !(t.isRun && headIsRun ts)
end

end SvelteSSR
