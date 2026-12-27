/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the server output of elements, attributes and text runs,
  and what hydration does with it (sec-elements-server, sec-expression-tag-server, sec-attribute-runtime-server,
  sec-namespaces-server, sec-attribute-runtime-hydration, sec-svelte-ignore).

  `Server.lean` merges two attributes whose names differ only in case, has no spread attributes on regular elements
  and no `defaultValue`, and its hydration knows neither `noscript`, nor form state, nor warnings. The language of
  this file (`Nd`) has comments, texts, elements with all kinds of attributes, `{@html}` tags and `{#if}` blocks:

  * `sL` is the server. It gives a tree of nodes (`DNode`), and `out` the text of that tree. The attributes of a start
    tag are written one after the other (`emitP`), or, with a spread attribute, from the merged object (`emitM`);
  * `loadL` is what the HTML parser of the host makes of that tree: nodes with an identity and with form state;
  * `hydL` hydrates these nodes. It walks the template with the `svelte-ignore` comments seen so far and records the
    elements and HTML tags that it adopts (`Adopted`), from which `warnings` computes the warnings.

  `class` and `style` have clauses of their own and are outside the model: such a start tag gives a model error. The
  attributes (`tagAttrs`) of a `select` or `textarea` with a `value` or default are in the model; the content that the
  `value` of a `select` or a `defaultValue` selects or gives is not, so such a node gives one (`nodeAttrs`). The theorems are in
  `Pkg02Markup15Attrs.lean`, `Pkg02Markup15Nodes.lean`, `Pkg02Markup15Hydrate.lean`, `Pkg02Markup15Ignore.lean` and
  `Pkg02Markup15Dev.lean`.
-/
import SvelteSSR.Pkg19CustomElements08Names
import SvelteRender.BindEventsExtMarkup
import SvelteRender.Pkg02Markup09Route
import SvelteRender.Pkg11Bindings05Hydrate
import SvelteStatic.Pkg02Markup05Scope

namespace SvelteSSR.Pkg02Markup15

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg02Markup09 (isEvent)
open SvelteStatic (isJsWhitespace isIgnoreComment)

set_option autoImplicit false

/-! ## The language -/

/-- What the clauses need of JavaScript and of the host besides `XCtx`: the href of a String that the URL parser
    resolves against the document base URL (none for a failure), and the value sanitization of an input type. -/
structure MCtx (V : Type) extends Pkg19CustomElements08.XCtx V where
  resolve : String → Option String
  san : String → String → String

/-- An attribute (its name as written, its value), a spread attribute, or a directive that has no server output, such as
    `use:f` or `transition:f`, with its text. -/
inductive It where
  | attr (n : String) (v : AVal)
  | spread (e : Js)
  | dir (d : String)
deriving Repr, BEq, Inhabited

/-- A node of a template. `pos` is the position of an element or HTML tag in the source, which names it in a warning;
    `ns` the namespace of the element (sec-namespaces). -/
inductive Nd where
  | text (ps : List TPart)
  | comment (data : String)
  | html (pos : Nat) (e : Js)
  | el (pos : Nat) (ns : Ns) (tag : String) (items : List It) (kids : List Nd)
  | ifb (test : Js) (a b : List Nd)
deriving Inhabited

variable {V : Type}

/-- Whether an item is a spread attribute. -/
def It.isSpread : It → Bool
  | .spread _ => true
  | _ => false

/-- The tag name in the output: in lower case in HTML (markup.element.server, ns.server-case). -/
def tagName (ns : Ns) (tag : String) : String := if isHtml ns then tag.toLower else tag

/-- A custom element: an HTML element whose name contains `-`, or with an attribute `is`. -/
def custom (ns : Ns) (tag : String) (items : List It) : Bool :=
  isHtml ns && (tag.contains '-' || items.any fun
    | .attr n _ => n == "is"
    | _ => false)

/-- The HTML element with the name `n`. -/
def isTag (n : String) (ns : Ns) (tag : String) : Bool := isHtml ns && tagName ns tag == n

/-- The namespace whose case rule the attribute names of an element follow (ns.server-case): that of its classification
    (sec-namespace-classification), not its own namespace. An element with an unknown name in SVG or MathML has lower-case
    attribute names, and a `rect` in a `div` keeps them. `a` and `title` count as SVG elements exactly in the SVG
    namespace: the model does not see the ancestors and children by which IsSvgElement decides. -/
def caseNs (ns : Ns) (tag : String) : Ns :=
  if BindEventsExt.Markup.svgNames.contains tag || (ns == .svg && (tag == "a" || tag == "title")) then .svg
  else if BindEventsExt.Markup.mathNames.contains tag then .mathml
  else .html

/-! ## Attributes on the server -/

/-- The attribute that `defaultValue` and `defaultChecked`, written exactly so, stand for (attr.server.default-value). -/
def dflt (n : String) : Option String :=
  if n == "defaultValue" then some "value" else if n == "defaultChecked" then some "checked" else none

/-- The same for a key of a merged object, whose case does not matter (the client normalizes it). -/
def dfltKey (k : String) : Option String :=
  if k.toLower == "defaultvalue" then some "value" else if k.toLower == "defaultchecked" then some "checked" else none

/-- The value of an attribute that is serialized under the name `nm`: that of EvaluateAttributeValue. A static attribute
    without a value has the empty String (attr.runtime.static), but `d`, a default, has the value true (ApplyAttribute).
    The empty String of an expression counts as absent for a boolean attribute (sec-attribute-runtime-server). -/
def value (S : MCtx V) (ns : Ns) (ce d : Bool) (sc : Scope V) (nm : String) (v : AVal) : R V V :=
  match v with
  | .bool => pure (if d then S.true_ else S.ofString "")
  | .text s => pure (S.ofString s)
  | v => do
    let w ← attrValue S.srv sc v
    pure (if isHtml ns && !ce && isBooleanAttr nm && S.string? w == some "" then S.undefined else w)

/-- Appends SerializeAttribute of the value `w` under the name `nm`. -/
def put (S : MCtx V) (ns : Ns) (nm : String) (w : V) (acc : List (String × String)) : R V (List (String × String)) := do
  match ← serializeAttr S.toSCtx (isHtml ns && isBooleanAttr nm) nm w with
  | some s => pure (acc ++ [(nm, s)])
  | none => pure acc

/-- The text of a static attribute, that is, one with a text-only value or without a value. -/
def staticText : AVal → Option String
  | .bool => some ""
  | .text s => some s
  | _ => none

/-- Appends the attribute `nm` with the value `v` on a start tag without a spread attribute: a static attribute with its
    text, also if the name is `hidden` or a boolean attribute name (sec-attribute-runtime-server), and any other with
    SerializeAttribute of its value. On an `option`, on a `select` with a `value` or `defaultValue` and on an `input` with
    a `defaultValue` or `defaultChecked`, the text of a static `hidden` or boolean attribute is a choice of the model. -/
def putAttr (S : MCtx V) (ns : Ns) (ce : Bool) (sc : Scope V) (nm : String) (v : AVal) (acc : List (String × String)) :
    R V (List (String × String)) :=
  match staticText v with
  | some s => pure (acc ++ [(nm, s)])
  | none => do
    let w ← value S ns ce false sc nm v
    put S ns nm w acc

/-- Whether one of the attributes has the name `t` in the output and a value, that of EvaluateAttributeValue, that is
    neither undefined nor null (attr.server.default-value). -/
def given (S : MCtx V) (ns : Ns) (sc : Scope V) (t : String) : List It → R V Bool
  | [] => pure false
  | .attr n v :: is =>
    if !isEvent n v && (dflt n).isNone && srvName ns n == t then do
      let w ← attrValue S.srv sc v
      if S.nullish w then given S ns sc t is else pure true
    else given S ns sc t is
  | .spread _ :: is | .dir _ :: is => given S ns sc t is

/-- The `value` of a `textarea` is its content (html.textarea.server), and that of a `select` gives the `selected`
    attributes of its options (html.select.server): they are not attributes of the element. -/
def isContent (ns : Ns) (tag nm : String) : Bool := (isTag "textarea" ns tag || isTag "select" ns tag) && nm == "value"

/-- The attributes of a start tag without a spread attribute, in source order (attr.server.serialize): `all` are the
    items of the start tag, `acc` what has been written. -/
def emitP (S : MCtx V) (ns : Ns) (tag : String) (ce : Bool) (sc : Scope V) (all : List It) :
    List It → List (String × String) → R V (List (String × String))
  | [], acc => pure acc
  | .spread _ :: is, acc | .dir _ :: is, acc => emitP S ns tag ce sc all is acc
  | .attr n v :: is, acc =>
    if isEvent n v then emitP S ns tag ce sc all is acc
    else match dflt n with
      | some t =>
        if isTag "input" ns tag then do
          if ← given S (caseNs ns tag) sc t all then emitP S ns tag ce sc all is acc
          else do
            let w ← value S ns ce true sc t v
            let acc ← put S ns t w acc
            emitP S ns tag ce sc all is acc
        else emitP S ns tag ce sc all is acc
      | none =>
        if isContent ns tag (srvName (caseNs ns tag) n) then emitP S ns tag ce sc all is acc
        else do
          let acc ← putAttr S ns ce sc (srvName (caseNs ns tag) n) v acc
          emitP S ns tag ce sc all is acc

/-- The entries of an item in the merged object (sec-applyspreadattributes step 2). -/
def entries (S : MCtx V) (ns : Ns) (sc : Scope V) : It → R V (List (String × V))
  | .attr n v =>
    if isEvent n v then pure []
    else do
      let w ← attrValue S.srv sc v
      pure [(srvName ns n, w)]
  | .spread e => do
    let o ← S.srv.eval sc e
    S.props o
  | .dir _ => pure []

/-- Sets a property of an object: a key keeps its place. -/
def setKey (l : List (String × V)) (p : String × V) : List (String × V) :=
  if l.any (·.1 == p.1) then l.map (fun q => if q.1 == p.1 then p else q) else l ++ [p]

/-- The merged object. -/
def merged (es : List (String × V)) : List (String × V) := es.foldl setKey []

/-- A noncharacter (Infra). -/
def isNonchar (c : Char) : Bool := (0xFDD0 ≤ c.toNat && c.toNat ≤ 0xFDEF) || c.toNat % 0x10000 ≥ 0xFFFE

/-- A code point with which a key of a spread attribute is omitted (attr.server.spread): white space, a quote, `>`, `/`, `=` or
    a noncharacter. That a key with another control character is serialized is a choice of the model. -/
def badChar (c : Char) : Bool :=
  isJsWhitespace c || c == '"' || c == '\'' || c == '>' || c == '/' || c == '=' || isNonchar c

/-- Whether a key of the merged object is omitted because of its name (attr.server.spread). -/
def badKey (k : String) : Bool :=
  k == "" || k.startsWith "$$" || k.toList.any badChar || (k.toLower.startsWith "on" && k.toList.length > 2)

/-- Whether the merged object has a value that is neither undefined nor null for the attribute `t`. -/
def givenM (S : MCtx V) (ns : Ns) (ce : Bool) (t : String) (m : List (String × V)) : Bool :=
  m.any fun p => Pkg19CustomElements08.spreadName ns ce p.1 == t && !S.isFn p.2 && !S.nullish p.2

/-- The attributes of a merged object `all`, in the order of its keys (attr.server.spread). -/
def emitM (S : MCtx V) (ns : Ns) (tag : String) (ce : Bool) (all : List (String × V)) :
    List (String × V) → List (String × String) → R V (List (String × String))
  | [], acc => pure acc
  | (k, v) :: m, acc =>
    if S.isFn v || badKey k then emitM S ns tag ce all m acc
    else match dfltKey k with
      | some t =>
        if isTag "input" ns tag && !givenM S (caseNs ns tag) ce t all then do
          let acc ← put S ns t v acc
          emitM S ns tag ce all m acc
        else emitM S ns tag ce all m acc
      | none =>
        if isContent ns tag (Pkg19CustomElements08.spreadName (caseNs ns tag) ce k) then emitM S ns tag ce all m acc
        else do
          let acc ← put S ns (Pkg19CustomElements08.spreadName (caseNs ns tag) ce k) v acc
          emitM S ns tag ce all m acc

/-- Whether a tag is a raw text name in another case, such as `sCRIPT`: such an element has a template as content, which
    the parser of the host reads as raw text (sec-raw-text-elements); it is outside the model. -/
def oddRaw (ns : Ns) (tag : String) : Bool := isHtml ns && isRaw tag.toLower.toList && !isRaw tag.toList

/-- Whether an attribute name of the output is outside the model: `class` and `style`. -/
def outside (nm : String) : Bool := nm == "class" || nm == "style"

/-- The attributes of a start tag on the server, names and values (sec-attribute-runtime-server). -/
def tagAttrs (S : MCtx V) (ns : Ns) (tag : String) (items : List It) (sc : Scope V) : R V (List (String × String)) :=
  if oddRaw ns tag || items.any (fun | .attr n _ => outside (srvName (caseNs ns tag) n) | _ => false) then
    throw (.model "an attribute outside the model")
  else if items.any It.isSpread then do
    let es ← mapR (entries S (caseNs ns tag) sc) items
    let m := merged es.flatten
    if m.any (fun p => outside p.1) then throw (.model "an attribute outside the model")
    else emitM S ns tag (custom ns tag items) m m []
  else emitP S ns tag (custom ns tag items) sc items items []

/-- Whether an element has the name of a void element in another case, such as `bR`, and content: it is not a void element of
    the component syntax (markup.void.case-sensitive), but the parser of the host reads it as one. -/
def oddVoid (ns : Ns) (tag : String) (kids : List Nd) : Bool :=
  isHtml ns && isVoid tag.toLower.toList && !isVoid tag.toList && !kids.isEmpty

/-- Whether the merged object gives an element a content that is outside the model: the value or `defaultValue` of a
    `select` with content selects options (html.select.server), the `defaultValue` of a `textarea` without a `value` is
    its content (html.textarea.server-default-value), and so is a `value` in another case. -/
def gives (S : MCtx V) (ns : Ns) (tag : String) (kids : List Nd) (m : List (String × V)) : Bool :=
  if isTag "select" ns tag then !kids.isEmpty && m.any fun p => dfltKey p.1 == some "value" || p.1.toLower == "value"
  else isTag "textarea" ns tag && ((m.any fun p => p.1 != "value" && p.1.toLower == "value") ||
    ((m.any fun p => dfltKey p.1 == some "value") && !m.any fun p => p.1 == "value" && !S.nullish p.2))

/-- The attributes of the start tag of a node, `tagAttrs`, unless its content is outside the model. -/
def nodeAttrs (S : MCtx V) (ns : Ns) (tag : String) (items : List It) (kids : List Nd) (sc : Scope V) :
    R V (List (String × String)) := do
  let as ← tagAttrs S ns tag items sc
  if oddVoid ns tag kids then throw (.model "content of a void name in another case")
  else if isTag "select" ns tag || isTag "textarea" ns tag then do
    let es ← mapR (entries S (caseNs ns tag) sc) items
    if gives S ns tag kids (merged es.flatten) then throw (.model "a value outside the model") else pure as
  else pure as

theorem nodeAttrs_ok {S : MCtx V} {ns : Ns} {tag : String} {items : List It} {kids : List Nd} {sc : Scope V}
    {as : List (String × String)} (h : nodeAttrs S ns tag items kids sc = .ok as) : tagAttrs S ns tag items sc = .ok as := by
  unfold nodeAttrs at h
  obtain ⟨as', ha, h⟩ := E.bind_ok h
  split at h
  · cases h
  · split at h
    · obtain ⟨es, _, h⟩ := E.bind_ok h
      split at h
      · cases h
      · cases E.pure_ok h; exact ha
    · cases E.pure_ok h; exact ha

/-- The text that the `value` of a `textarea` gives it on the server (html.textarea.server); none without one. -/
def areaText (S : MCtx V) (ns : Ns) (items : List It) (sc : Scope V) : R V (Option String) := do
  let es ← mapR (entries S ns sc) items
  match (merged es.flatten).find? (·.1 == "value") with
  | some p => if S.nullish p.2 then pure none else do
      let s ← S.text p.2
      pure (some s)
  | none => pure none

/-! ## Nodes on the server -/

/-- The attributes of a node. -/
def toD (as : List (String × String)) : List (Str × Str) := as.map fun a => (a.1.toList, a.2.toList)

section server
variable (S : MCtx V) (M : Markers)

mutual
/-- The server output of the nodes of a fragment, in order. -/
def sL (sc : Scope V) : List Nd → R V (List (DNode Unit))
  | [] => pure []
  | n :: ns => do
    let a ← sN sc n
    let b ← sL sc ns
    pure (a ++ b)
/-- The server output of a node (markup.expression-tag.server, markup.element.server). -/
def sN (sc : Scope V) : Nd → R V (List (DNode Unit))
  | .text ps => do
    let s ← textRun S.srv sc ps
    pure (if s = "" then [] else [.text s.toList])
  | .comment _ => pure []
  | .html _ e => do
    let v ← S.srv.eval sc e
    let s ← S.srv.text v
    pure (blk1 M .html (if s = "" then [] else [.raw s.toList]))
  | .el _ ns tag items kids => do
    let as ← nodeAttrs S ns tag items kids sc
    if isTag "textarea" ns tag then do
      let t ← areaText S ns items sc
      match t with
      | some s => pure [.element ns (tagName ns tag).toList (toD as) [] (if s = "" then [] else [.text s.toList])]
      | none => do
        let ks ← sL sc kids
        pure [.element ns (tagName ns tag).toList (toD as) [] ks]
    else do
      let ks ← sL sc kids
      pure [.element ns (tagName ns tag).toList (toD as) [] ks]
  | .ifb t a b => do
    let v ← S.srv.eval sc t
    if S.srv.truthy v then do
      let k ← sL sc a
      pure (blk1 M .ifT k)
    else do
      let k ← sL sc b
      pure (blk1 M .ifF k)
end
end server

/-- EscapeAttribute (sec-serializeattribute step 6): `&`, `"` and `<` only. -/
def escC (c : Char) : Str := if c = '&' then ampRef else if c = '"' then quotRef else if c = '<' then ltRef else [c]
/-- EscapeAttribute of a String. -/
def esc (s : Str) : Str := s.flatMap escC

/-- The text of an attribute. -/
def attrText (a : Str × Str) : Str := ' ' :: a.1 ++ '=' :: '"' :: esc a.2 ++ ['"']

mutual
/-- The HTML text of a node. The names of void elements count in every namespace (sec-void-elements); the content of a raw
    text element is written verbatim only in the HTML namespace (markup.element.server-raw), since the HTML parser reads
    it as ordinary text in SVG and MathML. -/
def out1 : DNode Unit → Str
  | .text d => escText d
  | .comment d => ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']
  | .raw h => h
  | .element ns n as _ cs =>
    '<' :: n ++ as.flatMap attrText ++ ['>'] ++
      (if isVoid n then [] else (if isHtml ns && isRaw n then rawText cs else out cs) ++ '<' :: '/' :: n ++ ['>'])
/-- The HTML text of a list of nodes. -/
def out : List (DNode Unit) → Str
  | [] => []
  | x :: xs => out1 x ++ out xs
end

/-! ## The DOM of the server output -/

/-- The attributes and the form state of a DOM element. -/
abbrev Form := Pkg11Bindings05.El Unit

/-- The value sanitization as the host of `Pkg11Bindings05.lean`, of which only this part is used. -/
def MCtx.host (S : MCtx V) : Pkg11Bindings05.Host Unit :=
  { san := S.san, parse := fun _ => [], innerText := fun _ => "", textFragment := fun _ => [], isFileList := fun _ => false }

/-- A DOM node: the Text nodes and elements of the target have an identity, a number. `fresh` is a Text node that
    hydration creates. -/
inductive DT where
  | text (id : Nat) (d : Str)
  | fresh (d : Str)
  | comment (d : Str)
  | raw (h : Str)
  | el (id : Nat) (ns : Ns) (name : Str) (st : Form) (kids : List DT)
deriving Inhabited

/-- The attributes that the HTML parser keeps: the first one of each name. -/
def firsts : List (String × String) → List (String × String)
  | [] => []
  | a :: as => a :: (firsts as).filter fun b => !(b.1 == a.1)

/-- The types of an `input` (HTML) that the `type` property can have. -/
def inputTypes : List String :=
  ["hidden", "text", "search", "tel", "url", "email", "password", "date", "month", "week", "time", "datetime-local",
   "number", "range", "color", "checkbox", "radio", "file", "submit", "image", "reset", "button"]

/-- The `type` property as far as the value mode depends on it: that of an `input`, `textarea`, or empty. -/
def typeOf (ns : Ns) (name : Str) (as : List (String × String)) : String :=
  if isHtml ns && name == "input".toList then
    match as.lookup "type" with
    | some t => if inputTypes.contains t.toLower then t.toLower else "text"
    | none => "text"
  else if isHtml ns && name == "textarea".toList then "textarea"
  else ""

/-- The state of an element that the parser creates: its attributes, the text of a `textarea`, and no value or
    checkedness of its own. -/
def born (ns : Ns) (name : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) : Form :=
  let l := firsts (as.map fun a => (String.ofList a.1, String.ofList a.2))
  { type := typeOf ns name l, attrs := l, value := none, checked := none, files := none, entry := "", writes := [],
    content := .dom (if isHtml ns && name == "textarea".toList then [.text (String.ofList (rawText cs))] else []) }

mutual
/-- The nodes that the host makes of server output, with new identities from `i`. -/
def load1 (i : Nat) : DNode Unit → DT × Nat
  | .text d => (.text i d, i + 1)
  | .comment d => (.comment d, i)
  | .raw h => (.raw h, i)
  | .element ns n as _ cs =>
    let r := loadL (i + 1) cs
    (.el i ns n (born ns n as cs) (if isHtml ns && n == "textarea".toList then [] else r.1), r.2)
/-- `load1` of each node. -/
def loadL (i : Nat) : List (DNode Unit) → List DT × Nat
  | [] => ([], i)
  | x :: xs =>
    let r := load1 i x
    let q := loadL r.2 xs
    (r.1 :: q.1, q.2)
end

/-! ## Attributes in hydration -/

/-- Whether a value is not static: an expression or several chunks. -/
def isDyn : AVal → Bool
  | .expr _ | .concat _ => true
  | _ => false

/-- The client values of the attributes that hydration applies: the dynamic ones, or all of the merged object of a start
    tag with a spread attribute, without the keys that are not applied. -/
def clientVals (S : MCtx V) (ns : Ns) (tag : String) (items : List It) (sc : Scope V) : R V (List (String × V)) :=
  if items.any It.isSpread then do
    let es ← mapR (entries S (caseNs ns tag) sc) items
    pure (((merged es.flatten).filter fun p => !S.isFn p.2 && !badKey p.1).map fun p =>
      (Pkg19CustomElements08.spreadName (caseNs ns tag) (custom ns tag items) p.1, p.2))
  else do
    let es ← mapR (fun
      | .attr n v => if isDyn v then entries S (caseNs ns tag) sc (.attr n v) else pure []
      | _ => pure []) items
    pure es.flatten

/-- Applies the client value of one attribute to an element (sec-applyattribute, sec-applyspreadattributes): the `value`
    and `checked` properties, the defaults of an input (on another element they give no attribute; the one of a `textarea`
    is outside the model, and so is what the value of a `select` selects), and otherwise the content attribute; `src`, `srcset` and the
    `href` of a `link` keep the server value (attr.runtime.hydration-src). A nullish `value` is not applied here
    (hydrate.attribute.repair is about a server value that differs). -/
def applyV (S : MCtx V) (ns : Ns) (tag : String) (st : Form) (p : String × V) : R V Form :=
  if keepsServerValue (tagName ns tag).toList p.1.toList then pure st
  else if (isTag "input" ns tag || isTag "textarea" ns tag) && p.1 == "value" then
    if S.nullish p.2 then pure st else do
      let s ← S.text p.2
      pure (st.setVal S.host s)
  else if isTag "input" ns tag && p.1 == "checked" then pure { st with checked := some (S.truthy p.2) }
  else if isContent ns tag p.1 then pure st
  else match (if isTag "input" ns tag || !tag.contains '-' then dfltKey p.1 else none) with
    | some "value" =>
      if isTag "textarea" ns tag then throw (.model "the default value of a textarea in hydration")
      else if !isTag "input" ns tag then pure st
      else if S.nullish p.2 then pure st else do
        let s ← S.text p.2
        pure { st with attrs := Pkg11Bindings05.setAttr "value" s st.attrs }
    | some _ => if !isTag "input" ns tag then pure st else
      pure { st with attrs := if S.truthy p.2 then Pkg11Bindings05.setAttr "checked" "" st.attrs
                                       else Pkg11Bindings05.removeAttr "checked" st.attrs }
    | none => do
      let o ← serializeAttr S.toSCtx (isHtml ns && isBooleanAttr p.1) p.1 p.2
      pure { st with attrs := match o with
                              | some s => Pkg11Bindings05.setAttr p.1 s st.attrs
                              | none => Pkg11Bindings05.removeAttr p.1 st.attrs }

/-- Applies the client values in order. -/
def applyL (S : MCtx V) (ns : Ns) (tag : String) : List (String × V) → Form → R V Form
  | [], st => pure st
  | p :: ps, st => do
    let st ← applyV S ns tag st p
    applyL S ns tag ps st

/-- Whether the start tag or its merged object has `defaultValue` or `defaultChecked`. -/
def hasDefault (items : List It) (vals : List (String × V)) : Bool :=
  items.any (fun | .attr n _ => (dflt n).isSome | _ => false) ||
    (items.any It.isSpread && vals.any fun p => (dfltKey p.1).isSome)

/-- Whether an item is an attribute named `value` (or `checked`, if `c`) in the output whose value is not static, or a
    spread attribute. -/
def controls (ns : Ns) (c : Bool) : It → Bool
  | .attr n v => isDyn v && (srvName ns n == "value" || (c && srvName ns n == "checked"))
  | .spread _ => true
  | .dir _ => false

/-- Whether the `value` and `checked` attributes of the server are removed from an element
    (attr.runtime.hydration-remove-defaults). -/
def dropsAttrs (ns : Ns) (tag : String) (items : List It) (vals : List (String × V)) : Bool :=
  isTag "input" ns tag && !hasDefault items vals && items.any (controls (caseNs ns tag) true)

/-- Whether the child text of a `textarea` is removed (attr.runtime.hydration-remove-defaults). -/
def dropsText (ns : Ns) (tag : String) (items : List It) : Bool :=
  isTag "textarea" ns tag && items.any (controls (caseNs ns tag) false)

/-- Removes the child text of a `textarea`; its `value` property stays. -/
def dropText (S : MCtx V) (st : Form) : Form :=
  { st with content := .dom [], value := some (st.val S.host) }

/-- The state of an adopted element after hydration, from the state `st` that it had. -/
def hydForm (S : MCtx V) (ns : Ns) (tag : String) (items : List It) (vals : List (String × V)) (st : Form) : R V Form := do
  let st ← applyL S ns tag vals st
  pure (if dropsAttrs ns tag items vals then Pkg11Bindings05.strip S.host st
    else if dropsText ns tag items then dropText S st else st)

/-! ## Hydration -/

/-- An element or HTML tag that hydration adopts: `ign` are the codes of the `svelte-ignore` comments that apply to it or
    to a node around it; `srcs` the client values of the attributes whose server value stays, `found` the state of the
    element before, `dirs` the directives that hydration applies to it; for an HTML tag the String values of both sides. -/
inductive Adopted where
  | el (pos : Nat) (ign : List String) (id : Nat) (found : Form) (srcs : List (String × String)) (dirs : List String)
  | html (pos : Nat) (ign : List String) (server client : String)
deriving Inhabited

/-- The directives of a start tag. -/
def dirsOf (items : List It) : List String := items.filterMap fun
  | .dir d => some d
  | _ => none

/-- Why hydration stops: an exception (or a construct outside the model), or a mismatch. -/
inductive HErr (V : Type) where
  | err (e : Err V)
  | mismatch

/-- A computation of hydration. -/
abbrev HR (V α : Type) := Except (HErr V) α

/-- The String of a client value: empty for undefined and null. -/
def clientText (S : MCtx V) (v : V) : R V String := if S.nullish v then pure "" else S.text v

/-- The name and the String of the client value of an attribute whose server value is kept. -/
def srcOf (S : MCtx V) (p : String × V) : R V (String × String) := do
  let s ← clientText S p.2
  pure (p.1, s)

/-- An evaluation in hydration. -/
def up {α : Type} : R V α → HR V α
  | .ok a => .ok a
  | .error e => .error (.err e)

/-- The codes that a comment ignores (SvelteIgnoreCodes, sec-svelteignorecodes). -/
def codesOf (runes : Bool) (data : String) : List String :=
  if isIgnoreComment data then SvelteStatic.Ctx.ignoreCodes runes data else []

/-- What is left of the comments before a text run (sec-svelte-ignore-scope): all, unless the run has an expression
    tag, which is a node to which they apply. -/
def past (ps : List TPart) (own : List String) : List String :=
  if ps.all (fun | .text _ => true | .expr _ => false) then own else []

/-- What hydration of a fragment gives: the DOM nodes, the nodes after them, and what was adopted. -/
abbrev HOut := List DT × List DT × List Adopted

/-- The String of an HTML tag in the server output: the content between its markers. -/
def rawOf : List DT → String × List DT
  | .raw h :: r => (String.ofList h, r)
  | r => ("", r)

section hyd
variable (S : MCtx V) (M : Markers) (runes : Bool)

/-- The end of a block: the two markers after its content. -/
def closeB : List DT → HR V (List DT)
  | .comment a :: .comment b :: r => if a = M.sep ∧ b = M.close then .ok r else .error .mismatch
  | _ => .error .mismatch

mutual
/-- Hydrates the nodes of a fragment at the cursor. `inh` are the codes ignored for the whole fragment, `own` those of
    the comments since the last node that is neither a comment nor a text (an expression tag is such a node). -/
def hydL (inh own : List String) (sc : Scope V) : List Nd → List DT → HR V HOut
  | [], D => .ok ([], D, [])
  | .comment d :: ns, D => hydL inh (own ++ codesOf runes d) sc ns D
  | .text ps :: ns, D => do
    let s ← up (textRun S.srv sc ps)
    let r : List DT × List DT := match D with
      | .text i _ :: D => ([.text i s.toList], D)
      | D => (if s = "" then [] else [.fresh s.toList], D)
    let q ← hydL inh (past ps own) sc ns r.2
    pure (r.1 ++ q.1, q.2)
  | n :: ns, D => do
    let r ← hydN (inh ++ own) sc n D
    let q ← hydL inh [] sc ns r.2.1
    pure (r.1 ++ q.1, q.2.1, r.2.2 ++ q.2.2)
/-- Hydrates a node that is neither a comment nor a text; `ign` are the codes ignored for it. -/
def hydN (ign : List String) (sc : Scope V) : Nd → List DT → HR V HOut
  | .html pos e, D => do
    let v ← up (S.srv.eval sc e)
    let s ← up (S.srv.text v)
    match D with
    | .comment a :: D =>
      if a = M.opening .html then do
        let r := rawOf D
        let D ← closeB M r.2
        -- the content of the server stays (hydrate.html)
        pure (.comment a :: (if r.1 = "" then [] else [.raw r.1.toList]) ++ [.comment M.sep, .comment M.close], D,
          [.html pos ign r.1 s])
      else .error .mismatch
    | _ => .error .mismatch
  | .el pos ns tag items kids, D =>
    match D with
    | .el i ns' name st ks :: D =>
      if ns' = ns ∧ name = (tagName ns tag).toList then
        -- markup.element.noscript-hydrate: adopted as it is
        if isTag "noscript" ns tag then .ok ([.el i ns' name st ks], D, [])
        else do
          let vals ← up (clientVals S ns tag items sc)
          let srcs ← up (mapR (srcOf S) (vals.filter fun p => keepsServerValue (tagName ns tag).toList p.1.toList))
          let st' ← up (hydForm S ns tag items vals st)
          if isTag "textarea" ns tag then pure ([.el i ns' name st' ks], D, [.el pos ign i st srcs (dirsOf items)])
          else do
            let r ← hydL ign [] sc kids ks
            if r.2.1.isEmpty then pure ([.el i ns' name st' r.1], D, .el pos ign i st srcs (dirsOf items) :: r.2.2)
            else .error .mismatch
      else .error .mismatch
    | _ => .error .mismatch
  | .ifb t a b, D => do
    let v ← up (S.srv.eval sc t)
    match D with
    | .comment c :: D =>
      if S.srv.truthy v then
        if c = M.opening .ifT then do
          let r ← hydL ign [] sc a D
          let D ← closeB M r.2.1
          pure (.comment c :: r.1 ++ [.comment M.sep, .comment M.close], D, r.2.2)
        else .error .mismatch
      else if c = M.opening .ifF then do
        let r ← hydL ign [] sc b D
        let D ← closeB M r.2.1
        pure (.comment c :: r.1 ++ [.comment M.sep, .comment M.close], D, r.2.2)
      else .error .mismatch
    | _ => .error .mismatch
  | .text _, D | .comment _, D => .ok ([], D, [])
end

/-- Hydrates a component whose template is `ns` over the nodes `D`: all of them must be claimed. -/
def hydrate (sc : Scope V) (ns : List Nd) (D : List DT) : HR V (List DT × List Adopted) := do
  let r ← hydL S M runes [] [] sc ns D
  if r.2.1.isEmpty then pure (r.1, r.2.2) else .error .mismatch
end hyd

/-! ## Warnings -/

/-- `hydration_attribute_changed` -/
def attributeChanged : String := "hydration_attribute_changed"
/-- `hydration_html_changed` -/
def htmlChanged : String := "hydration_html_changed"

/-- A runtime warning: its code and the position of the element or HTML tag. -/
structure Warn where
  code : String
  pos : Nat
deriving Repr, DecidableEq, Inhabited

/-- The two Strings are the same URL. -/
def sameUrl (S : MCtx V) (a b : String) : Bool :=
  a == b || (match S.resolve a, S.resolve b with
    | some x, some y => x == y
    | _, _ => false)

/-- The parts of a list at the code points that satisfy `p`. -/
def splitL (p : Char → Bool) : Str → List Str
  | [] => [[]]
  | c :: cs =>
    if p c then [] :: splitL p cs
    else match splitL p cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- The candidates of a `srcset`: the URL and the descriptors of each part between commas. -/
def candidates (s : String) : List (String × List String) :=
  (splitL (· == ',') s.toList).map fun c =>
    let ts := (splitL isJsWhitespace c).filter (!·.isEmpty) |>.map String.ofList
    (ts.head?.getD "", ts.drop 1)

/-- The two lists of candidates have the same length, URLs and descriptors. -/
def sameCands (S : MCtx V) : List (String × List String) → List (String × List String) → Bool
  | [], [] => true
  | a :: as, b :: bs => sameUrl S a.1 b.1 && a.2 == b.2 && sameCands S as bs
  | _, _ => false

/-- Whether the client value `s` of the attribute `k` differs from the server value `a`
    (attr.runtime.hydration-src-warning). -/
def changed (S : MCtx V) (k a s : String) : Bool :=
  if k == "srcset" then !sameCands S (candidates a) (candidates s) else !sameUrl S a s

/-- The warnings of an adopted node in development mode (attr.runtime.hydration-src-warning, markup.ignore.runtime). -/
def warn1 (S : MCtx V) : Adopted → List Warn
  | .el pos ign _ found srcs _ =>
    if ign.contains attributeChanged then []
    else (srcs.filter fun p => changed S p.1 ((found.attr p.1).getD "") p.2).map fun _ => ⟨attributeChanged, pos⟩
  | .html pos ign a b => if ign.contains htmlChanged || a == b then [] else [⟨htmlChanged, pos⟩]

/-- The warnings of a hydration. -/
def warnings (S : MCtx V) (dev : Bool) (l : List Adopted) : List Warn := if dev then l.flatMap (warn1 S) else []

end SvelteSSR.Pkg02Markup15
