/-
  Annex D.7 (SvelteSSR): server rendering of the core language of SvelteRender
  (sec-annex-d-ssr-render).

  The server renders the same core language as the client model (`SvelteRender.RNode`), with the
  same abstract operations on JavaScript values (`SvelteRender.RCtx`, extended to `SCtx` with what
  only the server uses), and the same shared functions for text runs, scopes, classes and styles.
  Where the specification makes the server differ from the client, the server model follows the
  server clauses:

  * event attributes are not evaluated (event.server.omitted);
  * the key expressions of `#key` and of keyed `#each` blocks are not evaluated
    (key.server.no-evaluation, each.server.key);
  * an `#await` block renders its pending fragment for a thenable and its then clause for any
    other value (await.server.pending, await.server.value);
  * a boundary whose content throws propagates the exception, unless `render` has a
    `transformError` function and the boundary a `failed` snippet, which is then rendered with the
    transformed error and a function that does nothing (svelte-boundary.server.default-rethrow,
    svelte-boundary.server.failed, svelte-boundary.server.no-failed);
  * attributes are serialized with SerializeAttribute (sec-serializeattribute,
    attr.server.serialize), not applied with ApplyAttribute;
  * `{@html}` writes the String of its value verbatim (html-tag.server).

  The output is a list of DOM nodes (`DNode`) with hydration markers (`Markers`): the markers are
  a parameter, since their text is implementation-defined (sec-hydration-markers), and the
  theorems hold for every choice that satisfies `Markers.OK`.
-/
import SvelteSSR.RoundTrip
import SvelteRender.WFProofs
import SvelteRender.Events

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

/-! ## Hydration markers -/

/-- What a hydration marker opens (sec-hydration-markers, sec-annex-d-ssr-markers): the root, the
    branches of `#if` blocks, the items or the else fragment of `#each` blocks, `#key` blocks, the
    three branches of `#await` blocks, render tags, components, `svelte:element` without and with
    an element, boundaries showing their content or their `failed` snippet, HTML tags, and the
    head content of a component. -/
inductive Branch where
  | root | ifT | ifF | each | eachElse | key | await0 | await1 | await2 | call | comp
  | dynNone | dynSome | boundary | boundaryFailed | html | head
deriving Repr, BEq, DecidableEq, Inhabited

/-- The branch of an `#await` block that shows branch `b` (0 pending, 1 then, 2 catch) (sec-annex-d-ssr-markers). -/
def Branch.ofAwait : Nat → Branch
  | 0 => .await0
  | 1 => .await1
  | _ => .await2

/-- A choice of hydration markers (sec-hydration-markers: their text is implementation-defined):
    the comment data that opens each kind of block, the comment that ends a block, the comment
    that ends each item of a block, and the comments that hydration recognizes as opening a block
    (sec-annex-d-ssr-markers). -/
structure Markers where
  opening : Branch → Str
  close : Str
  sep : Str
  isOpen : Str → Bool

/-- The conditions on a choice of markers under which the theorems hold
    (sec-annex-d-ssr-markers): every marker can be serialized in a comment, every opening marker
    is recognized as one, different branches have different opening markers, and the end and
    item markers are not opening markers and differ. -/
structure Markers.OK (M : Markers) : Prop where
  opening_ok : ∀ b, commentOK (M.opening b) = true
  close_ok : commentOK M.close = true
  sep_ok : commentOK M.sep = true
  opening_isOpen : ∀ b, M.isOpen (M.opening b) = true
  opening_inj : ∀ b b', M.opening b = M.opening b' → b = b'
  close_not_open : M.isOpen M.close = false
  sep_not_open : M.isOpen M.sep = false
  sep_ne_close : M.sep ≠ M.close

/-- A block with one item in the server output: its opening marker, its content, the item
    marker and the end marker (sec-annex-d-ssr-markers). -/
def blk1 {L : Type} (M : Markers) (b : Branch) (content : List (DNode L)) : List (DNode L) :=
  .comment (M.opening b) :: content ++ [.comment M.sep, .comment M.close]

/-- The items of a block in the server output, each followed by the item marker
    (sec-annex-d-ssr-markers). -/
def itemsOut {L : Type} (M : Markers) : List (List (DNode L)) → List (DNode L)
  | [] => []
  | it :: its => it ++ .comment M.sep :: itemsOut M its

/-- The root of the server output: the root marker, the content and the end marker
    (sec-annex-d-ssr-markers, sec-hydrate step 2). -/
def rootOut {L : Type} (M : Markers) (b : Branch) (content : List (DNode L)) : List (DNode L) :=
  .comment (M.opening b) :: content ++ [.comment M.close]

/-! ## The server context -/

/-- The abstract operations of server rendering (sec-annex-d-ssr-render): those of client
    rendering (`RCtx`), and IsThenable (sec-isthenable, await.server.pending), the Boolean value
    of a Boolean (for `translate`, attr.server.translate), the `transformError` option of `render`
    (sec-render-options, svelte-boundary.server.failed) and the function that does nothing that a
    `failed` snippet receives on the server. -/
structure SCtx (V : Type) extends RCtx V where
  isThenable : V → Bool
  boolOf? : V → Option Bool
  transformError : Option (V → R V V)
  noop : V

variable {V : Type}

/-- The context in which the server evaluates the template, which is also the one in which
    hydration evaluates it: an `#await` block sees a thenable as pending, whether or not it has
    settled, and any other value as its value (await.server.pending, await.server.value,
    await.hydrate.pending) (sec-annex-d-ssr-render). -/
def SCtx.srv (S : SCtx V) : RCtx V :=
  { S.toRCtx with
    awaitState := fun v => if S.isThenable v then pure .pending else pure (.value v) }

/-- The facts of ECMA-262 on the oracle that the agreement of SerializeAttribute and ApplyAttribute
    uses (sec-annex-d-ssr-render): ToString of a String is that String, and a String made by
    `ofString` is that String, and is neither undefined nor null. -/
structure SCtx.Lawful (S : SCtx V) : Prop where
  text_string : ∀ v s, S.string? v = some s → S.text v = .ok s
  string_ofString : ∀ s, S.string? (S.ofString s) = some s
  nullish_ofString : ∀ s, S.nullish (S.ofString s) = false

/-! ## Attributes -/

/-- The boolean attribute names (sec-attribute-value-evaluation, attr.runtime.boolean). -/
def booleanAttrNames : List String :=
  ["allowfullscreen", "async", "autofocus", "autoplay", "checked", "controls", "default", "defer",
   "disabled", "disablepictureinpicture", "disableremoteplayback", "formnovalidate",
   "indeterminate", "inert", "ismap", "loop", "multiple", "muted", "nomodule", "novalidate",
   "open", "playsinline", "readonly", "required", "reversed", "seamless", "selected",
   "webkitdirectory"]

/-- Is `n` a boolean attribute name (sec-attribute-value-evaluation). -/
def isBooleanAttr (n : String) : Bool := booleanAttrNames.contains n

/-- Is the namespace HTML (sec-namespaces). -/
def isHtml : Ns → Bool
  | .html => true
  | _ => false

/-- SerializeAttribute(name, value, isBoolean) (sec-serializeattribute, attr.server.serialize,
    attr.server.boolean, attr.server.nullish, attr.server.hidden, attr.server.translate): the
    value of the attribute in the server output, or none when it is omitted. The escaping of
    step 6 is part of the serialization of the start tag (`serAttr`). -/
def serializeAttr (S : SCtx V) (isBool : Bool) (name : String) (v : V) : R V (Option String) :=
  let isBool := isBool || (name == "hidden" && S.string? v != some "until-found")
  if S.nullish v then pure none
  else if isBool && !S.truthy v && S.string? v != some "" then pure none
  else
    let v := if name == "translate" then
        (match S.boolOf? v with
         | some true => S.ofString "yes"
         | some false => S.ofString "no"
         | none => v)
      else v
    if isBool then pure (some "")
    else do
      let s ← S.text v
      pure (some s)

/-- Whether an attribute value is covered by attr.runtime.boolean: a value that is not text-only
    of a boolean attribute name on an HTML element that is not a custom element and has no spread
    attribute; before SerializeAttribute its empty String is replaced by null
    (sec-attribute-runtime-server). -/
def boolCovered (ns : Ns) (tag : String) (spread : Bool) (name : String) (a : AVal) : Bool :=
  !spread && isHtml ns && !tag.contains '-' && isBooleanAttr name &&
    (match a with
     | .expr _ | .concat _ => true
     | _ => false)

/-- One item of a start tag on the server (sec-attribute-runtime-server): an attribute is
    evaluated with EvaluateAttributeValue (sec-evaluateattributevalue) and serialized with
    SerializeAttribute under its ASCII-lowercased name in HTML (attr.server.serialize); an event
    attribute is not evaluated (event.server.omitted); `class`, `style` and the directives
    contribute as on the client (attr.class.server, class.server, attr.style.server,
    style.server). As on the client, a later attribute of the same name replaces an earlier one. -/
def srvStep (S : SCtx V) (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    (acc : AttrAcc V) : RAttr → R V (AttrAcc V)
  | .attr name v => do
    let w ← attrValue S.srv sc v
    let w := if boolCovered ns tag spread name v && S.string? w == some "" then S.undefined else w
    let nm := if isHtml ns then name.toLower else name
    let o ← serializeAttr S (isHtml ns && isBooleanAttr nm) nm w
    let rest := acc.attrs.filter (fun p => p.1 != nm)
    match o with
    | some s => pure { acc with attrs := rest ++ [(nm, s)] }
    | none => pure { acc with attrs := rest }
  | .event _ _ => pure acc
  | .classAttr v clsx => attrStep S.srv spread sc acc (.classAttr v clsx)
  | .styleAttr v => attrStep S.srv spread sc acc (.styleAttr v)
  | .classDir n e => attrStep S.srv spread sc acc (.classDir n e)
  | .styleDir n v imp => attrStep S.srv spread sc acc (.styleDir n v imp)

/-- The state of an element in the server output (sec-attribute-runtime-server): its attributes,
    its class tokens (ClassTokenSet, class.server) and its style declarations (StyleDeclarations,
    style.server), without listeners. -/
def srvData (S : SCtx V) (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V)
    (as : List RAttr) : R V (EData V) := do
  let acc ← as.foldlM (srvStep S ns tag spread sc) {}
  pure { attrs := acc.attrs, classes := classState acc.classBase acc.classDirBase acc.classDirs,
         style := styleState acc.styleBase acc.styleDirs, listeners := [] }

/-- The text of a list of style declarations (style.server, attr.style.server): `name: value`,
    with ` !important` for an important declaration, separated by `; ` (sec-annex-d-ssr-render). -/
def serDecls (ds : List (String × String × Bool)) : String :=
  "; ".intercalate (ds.map fun d => d.1 ++ ": " ++ d.2.1 ++ (if d.2.2 then " !important" else ""))

/-- The attributes of an element of the abstract DOM, as written in HTML
    (sec-annex-d-ssr-render): its content attributes in order, then `class` as its tokens
    separated by a space (attr.class.server, class.server), then `style` as its declarations
    (attr.style.server, style.server), omitted when there are none. The abstract DOM of
    SvelteRender records the class tokens and the declarations, not the Strings of these
    attributes, so this is the form in which the model writes them, on the server and in the DOM
    that it compares (sec-annex-d-ssr-simplifications). -/
def dAttrs (d : EData V) : List (Str × Str) :=
  d.attrs.map (fun p => (p.1.toList, p.2.toList)) ++
    (match d.classes with
     | some toks => [("class".toList, (" ".intercalate toks).toList)]
     | none => []) ++
    (match d.style with
     | some ds => if ds.isEmpty then [] else [("style".toList, (serDecls ds).toList)]
     | none => [])

/-! ## Server rendering -/

section server
variable (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → R V (List (DNode L)))

mutual
/-- The server output of the nodes of a fragment, in order (sec-ssr-construct-output,
    markup.fragment.order). -/
def sList (sc : Scope V) : List RNode → R V (List (DNode L))
  | [] => pure []
  | n :: ns => do
    let a ← sNode sc n
    let b ← sList sc ns
    pure (a ++ b)

/-- The server output of one node (sec-ssr-construct-output; the file header lists where it
    differs from the client). -/
def sNode (sc : Scope V) : RNode → R V (List (DNode L))
  | .text parts => do
    -- markup.expression-tag.server: an empty text run has no serialization
    let s ← textRun S.srv sc parts
    pure (if s = "" then [] else [.text s.toList])
  | .html e => do
    -- html-tag.server
    let v ← S.srv.eval sc e
    let s ← S.srv.text v
    pure (blk1 M .html (if s = "" then [] else [.raw s.toList]))
  | .element ns tag as cs => do
    -- markup.element.server, sec-attribute-runtime-server
    let d ← srvData S ns tag false sc as
    let s ← fragScope S.srv sc cs
    let kids ← sList s cs
    pure [.element ns tag.toList (dAttrs d) [] kids]
  | .dynamic ns te as cs => do
    -- svelte-element.server
    let v ← S.srv.eval sc te
    if S.srv.truthy v then
      match S.srv.string? v with
      | some t => do
        let d ← srvData S (creationNs ns t) (normTag (creationNs ns t) t) true sc as
        let s ← fragScope S.srv sc cs
        let kids ← sList s cs
        pure (blk1 M .dynSome
          [.element (creationNs ns t) (normTag (creationNs ns t) t).toList (dAttrs d) [] kids])
      | none => throw (.model "svelte:element: the tag is not a String")
    else pure (blk1 M .dynNone [])
  | .ifb t c a => do
    -- if.server
    let v ← S.srv.eval sc t
    if S.srv.truthy v then do
      let s ← fragScope S.srv sc c
      let k ← sList s c
      pure (blk1 M .ifT k)
    else do
      let s ← fragScope S.srv sc a
      let k ← sList s a
      pure (blk1 M .ifF k)
  | .each coll ctx idx _ body fb => do
    -- each.server, each.server.key: the key is not evaluated
    let v ← S.srv.eval sc coll
    let xs ← S.srv.list v
    let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope S.srv sc ctx idx x i)
    if xs.isEmpty then do
      let s ← fragScope S.srv sc fb
      let f ← sList s fb
      pure (blk1 M .eachElse f)
    else do
      let parts ← mapR (fun s0 => do
        let s ← fragScope S.srv s0 body
        sList s body) scs
      pure (rootOut M .each (itemsOut M parts))
  | .key _ body => do
    -- key.server, key.server.no-evaluation
    let s ← fragScope S.srv sc body
    let c ← sList s body
    pure (blk1 M .key c)
  | .await e pend tp tb cp cb hasCatch => do
    -- await.server.pending, await.server.value
    let v ← S.srv.eval sc e
    let st ← S.srv.awaitState v
    match st with
    | .pending => do
      let s ← fragScope S.srv sc pend
      let c ← sList s pend
      pure (blk1 M .await0 c)
    | .value w => do
      let bs ← match tp with
        | none => pure []
        | some p => S.srv.bind sc p w
      let s ← fragScope S.srv (valBinds bs ++ sc) tb
      let c ← sList s tb
      pure (blk1 M .await1 c)
    | .rejected w =>
      if hasCatch then do
        let bs ← match cp with
          | none => pure []
          | some p => S.srv.bind sc p w
        let s ← fragScope S.srv (valBinds bs ++ sc) cb
        let c ← sList s cb
        pure (blk1 M .await2 c)
      else throw (.js w)
  | .snippet _ _ => pure []
  | .constTag _ _ => pure []
  | .render f args opt =>
    -- render.server
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← args.mapM (S.srv.eval sc)
      match P.snip sid with
      | some d => do
        let s ← snippetScope S.srv clo d vs
        let c ← call s d.body
        pure (blk1 M .call c)
      | none => throw (.model "unknown snippet")
    | some (.val v) =>
      if opt && S.srv.nullish v then pure [] else throw (.model "render tag: not a snippet")
    | none => if opt then pure [] else throw (.model "render tag: unknown snippet")
  | .comp name props snips => do
    -- sec-component-instantiation-server
    let vals ← props.mapM (fun (n, a) => do
      let v ← attrValue S.srv sc a
      pure (n, v))
    match P.comp name with
    | some d => do
      let s ← propScope S.srv sc d vals snips
      let c ← call s d.body
      pure (blk1 M .comp c)
    | none => throw (.model "unknown component")
  | .boundary failed cs =>
    -- svelte-boundary.server.content, svelte-boundary.server.failed,
    -- svelte-boundary.server.default-rethrow, svelte-boundary.server.no-failed
    match (do let s ← fragScope S.srv sc cs; sList s cs) with
    | .ok f => pure (blk1 M .boundary f)
    | .error (.js e) =>
      match failed, S.transformError with
      | some sid, some tf => match P.snip sid with
        | some d => do
          let e' ← tf e
          let s ← snippetScope S.srv sc d [e', S.noop]
          let c ← call s d.body
          pure (blk1 M .boundaryFailed c)
        | none => throw (.model "unknown snippet")
      | _, _ => throw (.js e)
    | .error err => throw err
end

end server

/-- `sRender P S M fuel sc ns`: the server output of the fragment `ns` in scope `sc`
    (RenderInstance, sec-renderinstance), expanding components and snippets at most `fuel` levels
    deep, as `render` does (sec-annex-d-ssr-render). -/
def sRender (P : Prog) (S : SCtx V) (M : Markers) {L : Type} :
    Nat → Scope V → List RNode → R V (List (DNode L))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, ns => do
    let s ← fragScope S.srv sc ns
    sList P S M (sRender P S M n) s ns

/-! ## Special elements, body and head -/

/-- Whether a tag name of the DOM nodes is that of a special element that is not in place
    (sec-cleanfragmentnodes step 1): the pseudo-elements of `svelte:window`, `svelte:document`,
    `svelte:body` and `svelte:head` (`SvelteRender.specialTags`). -/
def dSpecial (n : Str) : Bool := specialTags.any (fun t => t.toList == n)

/-- The tag name of the pseudo-element of `svelte:head` (sec-svelte-head). -/
def headName : Str := "svelte:head".toList

mutual
/-- The DOM nodes without the special elements, which are not in place
    (sec-cleanfragmentnodes step 1, svelte-window.server, svelte-document.server,
    svelte-body.server, svelte-head.server): `SvelteRender.Tree.strip` for DOM nodes. -/
def dStrip {L : Type} : DNode L → List (DNode L)
  | .element ns n as ls cs => if dSpecial n then [] else [.element ns n as ls (dStripL cs)]
  | x => [x]

/-- `dStrip` of each node of a list (sec-cleanfragmentnodes). -/
def dStripL {L : Type} : List (DNode L) → List (DNode L)
  | [] => []
  | t :: ts => dStrip t ++ dStripL ts
end

mutual
/-- The special elements of a node, in document order, with their children
    (sec-svelte-head): `SvelteRender.Tree.specials` for DOM nodes. -/
def dSpecials {L : Type} : DNode L → List (Str × List (DNode L))
  | .element _ n _ _ cs => (if dSpecial n then [(n, cs)] else []) ++ dSpecialsL cs
  | _ => []

/-- `dSpecials` of each node of a list (sec-svelte-head). -/
def dSpecialsL {L : Type} : List (DNode L) → List (Str × List (DNode L))
  | [] => []
  | t :: ts => dSpecials t ++ dSpecialsL ts
end

/-- The `head` of the server output (svelte-head.server, svelte-head.server.order): the content of
    each `svelte:head` element, in the order in which they are rendered, each between head
    markers (sec-hydration-markers, sec-annex-d-ssr-markers), as `SvelteRender.headL` collects it
    on the client. -/
def dHeadL {L : Type} (M : Markers) (xs : List (DNode L)) : List (DNode L) :=
  ((dSpecialsL xs).filter (fun x => x.1 == headName)).flatMap (fun x => blk1 M .head (dStripL x.2))

/-- The nodes of the `body` and of the `head` of the server output (sec-rendercomponent,
    ssr.output.body, svelte-head.server): the root markers around the server output of the
    fragment without its special elements, and the content of its `svelte:head` elements. -/
def ssrTree (P : Prog) (S : SCtx V) (M : Markers) {L : Type} (fuel : Nat) (sc : Scope V)
    (ns : List RNode) : R V (List (DNode L) × List (DNode L)) := do
  let out ← sRender P S M fuel sc ns
  pure (rootOut M .root (dStripL out), dHeadL M out)

/-- The `body` and the `head` of the server output (sec-rendercomponent, ssr.output.body,
    svelte-head.server): the HTML text of `ssrTree`. -/
def ssr (P : Prog) (S : SCtx V) (M : Markers) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    R V (Str × Str) := do
  let t ← ssrTree (L := Unit) P S M fuel sc ns
  pure (serList t.1, serList t.2)

/-! ## The server output of a client instance -/

section srvOf
variable (M : Markers) {L : Type}

mutual
/-- The server output that corresponds to an instance of the client (sec-annex-d-ssr-render):
    what `sRender` gives when the client `mount`s the same fragment in the same scope
    (`sRender_mount`). -/
def srvOf : Inst V → List (DNode L)
  | .text _ s => if s = "" then [] else [.text s.toList]
  | .raw _ _ s => blk1 M .html (if s = "" then [] else [.raw s.toList])
  | .elem _ ns tag d cs => [.element ns tag.toList (dAttrs d) [] (srvOfL cs)]
  | .none => []
  | .ifb taken c => blk1 M (if taken then .ifT else .ifF) (srvOfL c)
  | .each items fbOn fb =>
    if fbOn then blk1 M .eachElse (srvOfL fb) else rootOut M .each (srvItems items)
  | .item _ c => srvOfL c
  | .key _ c => blk1 M .key (srvOfL c)
  | .await b c => blk1 M (Branch.ofAwait b) (srvOfL c)
  | .call _ c => blk1 M .call (srvOfL c)
  | .comp c => blk1 M .comp (srvOfL c)
  | .dyn t c => blk1 M (if t.isSome then .dynSome else .dynNone) (srvOfL c)
  | .boundary f c => blk1 M (if f.isSome then .boundaryFailed else .boundary) (srvOfL c)

/-- `srvOf` of a list of instances, in order (sec-annex-d-ssr-render). -/
def srvOfL : List (Inst V) → List (DNode L)
  | [] => []
  | x :: xs => srvOf x ++ srvOfL xs

/-- The items of an each block, each followed by the item marker (sec-annex-d-ssr-markers). -/
def srvItems : List (Inst V) → List (DNode L)
  | [] => []
  | x :: xs => srvOf x ++ .comment M.sep :: srvItems xs
end

end srvOf

mutual
/-- An instance in which every each block records either items or its else fragment, as `mount`
    creates them (`mount_eok`; sec-createeachblock step 3) (sec-annex-d-ssr-render). -/
def Inst.eok : Inst V → Bool
  | .elem _ _ _ _ cs => Inst.eokL cs
  | .ifb _ c => Inst.eokL c
  | .each items fbOn fb =>
    (if fbOn then items.isEmpty else fb.isEmpty) && Inst.eokL items && Inst.eokL fb
  | .item _ c => Inst.eokL c
  | .key _ c => Inst.eokL c
  | .await _ c => Inst.eokL c
  | .call _ c => Inst.eokL c
  | .comp c => Inst.eokL c
  | .dyn _ c => Inst.eokL c
  | .boundary _ c => Inst.eokL c
  | _ => true

/-- `Inst.eok` of each instance of a list (sec-annex-d-ssr-render). -/
def Inst.eokL : List (Inst V) → Bool
  | [] => true
  | x :: xs => Inst.eok x && Inst.eokL xs
end

/-! ## The DOM of the client, as DOM nodes -/

/-- The listeners of the abstract DOM: an event type and a handler value (sec-event-attributes). -/
abbrev Lis (V : Type) := String × V

mutual
/-- The DOM nodes of a tree of the abstract DOM of SvelteRender (sec-annex-d-ssr-render): a text
    node (also an empty one, which the client creates for an empty text run), an element with
    the attributes of `dAttrs` and its listeners, and the markup of an HTML tag. -/
def domOf : Tree V → List (DNode (Lis V))
  | .text s => [.text s.toList]
  | .raw s => if s = "" then [] else [.raw s.toList]
  | .elem ns t d cs => [.element ns t.toList (dAttrs d) d.listeners (domOfL cs)]

/-- `domOf` of a list of trees, in order (sec-annex-d-ssr-render). -/
def domOfL : List (Tree V) → List (DNode (Lis V))
  | [] => []
  | t :: ts => domOf t ++ domOfL ts
end

/-! ## Admissible templates -/

/-- An attribute whose serialization by SerializeAttribute (sec-serializeattribute) is the
    attribute that ApplyAttribute (sec-applyattribute) sets on the client, as SvelteRender models
    it (sec-annex-d-ssr-render): a name written in lowercase that is not a boolean attribute name,
    `hidden` (attr.server.hidden), `translate` (attr.server.translate), `class` or `style`, with a
    value (for an attribute without a value, step 6 of SerializeAttribute writes `true`, while
    the client sets the empty String, attr.runtime.static), and not one of the bound properties
    `bind:value` and `bind:checked` that SvelteRender records as attributes (the server output
    of bindings, bind.server.value, is not modelled). Directives, `class`, `style` and event
    attributes are admitted. -/
def attrAdm : RAttr → Bool
  | .attr name v =>
    name.toLower == name && !isBooleanAttr name && name != "hidden" && name != "translate" &&
      name != "class" && name != "style" && !name.startsWith "bind:" &&
      (match v with
       | .bool => false
       | _ => true)
  | _ => true

mutual
/-- An admissible node (sec-annex-d-ssr-render): every attribute of its elements and
    `svelte:element`s satisfies `attrAdm`, in its whole subtree. -/
def tadm : RNode → Bool
  | .element _ _ as cs => as.all attrAdm && tadmList cs
  | .dynamic _ _ as cs => as.all attrAdm && tadmList cs
  | .ifb _ c a => tadmList c && tadmList a
  | .each _ _ _ _ b f => tadmList b && tadmList f
  | .key _ b => tadmList b
  | .await _ p _ t _ c _ => tadmList p && tadmList t && tadmList c
  | .boundary _ cs => tadmList cs
  | _ => true

/-- `tadm` of each node of a fragment (sec-annex-d-ssr-render). -/
def tadmList : List RNode → Bool
  | [] => true
  | n :: ns => tadm n && tadmList ns
end

/-- An admissible program (sec-annex-d-ssr-render): the bodies of its snippets and components are
    admissible. -/
def progAdm (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → tadmList d.body = true) ∧
    (∀ name d, P.comp name = some d → tadmList d.body = true)

/-- `progAdm` as a check (sec-annex-d-ssr-render, sec-annex-d-ssr-executable): every snippet and
    component body of the program is admissible. -/
def progAdmB (P : Prog) : Bool :=
  P.snippets.all (fun s => tadmList s.2.body) && P.comps.all (fun c => tadmList c.2.body)

theorem lookup_mem {α β : Type} [BEq α] (f : β → Bool) :
    ∀ (l : List (α × β)) (a : α) (b : β), l.all (fun x => f x.2) = true → l.lookup a = some b →
      f b = true
  | [], _, _, _, h => by simp at h
  | (k, v) :: l, a, b, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.lookup] at h
    split at h
    · cases h; exact hl.1
    · exact lookup_mem f l a b hl.2 h

/-- `progAdmB` decides `progAdm` soundly (sec-annex-d-ssr-render). -/
theorem progAdmB_sound (P : Prog) (h : progAdmB P = true) : progAdm P := by
  simp only [progAdmB, Bool.and_eq_true] at h
  exact ⟨fun sid d hd => lookup_mem (fun d : SnipDef => tadmList d.body) _ _ _ h.1 hd,
    fun name d hd => lookup_mem (fun d : CompDef => tadmList d.body) _ _ _ h.2 hd⟩

end SvelteSSR
