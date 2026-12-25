/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: what a successful hydration repairs, runs and
  identifies (sec-hydrateroot, sec-hydration-repairs).

  The model has what `Hydrate.lean` leaves out and these requirements speak about: the `value` and
  `checked` properties of an `input`, the merged object of an element with spread attributes, text
  sequences whose server text the HTML parser split into several Text nodes, the value of an
  `{@html}` tag that the server records in development mode, `$props.id()`, and the callbacks that a
  flush runs (`$effect`, `onMount`, actions, attachments).

  A template (`Tm`) is evaluated by three functions:

  * `srv` is the server: it gives the instance that the server rendered. `ser` gives the nodes that
    parsing its HTML yields, with the hydration markers (sec-hydration-markers); a node has an
    identity, a number;
  * `inst` is the client. With the cursor `none` it creates nodes (`mount`); with a cursor it claims
    the nodes of the target (`hydrate`, step 2.b of sec-hydrateroot). One function does both, so
    that an instance script, an effect or a callback is treated in one place;
  * the values that the server and the client read are two environments (`Env`), which may differ
    everywhere: in texts, attributes, `{@html}` values and conditions of blocks.

  `inst` appends the callbacks to the queue of the state, in the order in which the effects are
  created, and `flush` runs them. The proofs are in `Pkg18SsrHydration05Proofs.lean` and
  `Pkg18SsrHydration05Reqs.lean`.
-/
import SvelteSSR.FullUpdate
import SvelteRender.Pkg09ControlFlow05Values

namespace SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

/-! ## Values and expressions -/

/-- A value of an expression, as far as texts, attributes and conditions distinguish them. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : Str)
deriving Repr, DecidableEq, Inhabited

/-- ToString (ECMA-262). -/
def Val.toStr : Val → Str
  | .undef => "undefined".toList
  | .null => "null".toList
  | .bool b => (if b then "true" else "false").toList
  | .num n => (toString n).toList
  | .str s => s

/-- Whether a value is `undefined` or `null`. -/
def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- StringifyTextValue (sec-stringifytextvalue); also the string value of an `{@html}` tag and of
    the `value` property (attr.runtime.value-property): `undefined` and `null` give the empty String. -/
def Val.text (v : Val) : Str := if v.nullish then [] else v.toStr

/-- ToBoolean (ECMA-262). -/
def Val.truthy : Val → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => !s.isEmpty

/-- What the expressions of a render read: the value of each variable, and the own properties, in
    order, of each object that is spread. The server and the client have one each. -/
structure Env where
  val : Str → Val
  obj : Str → List (Str × Val)

/-- An expression: a literal, a variable, or the constant initialized with `$props.id()`. -/
inductive Ex where
  | lit (v : Val)
  | var (n : Str)
  | uid
deriving Repr, DecidableEq, Inhabited

/-- Replaces the constant of `$props.id()` by the identifier of the instance. -/
def Ex.res (u : Option Str) : Ex → Ex
  | .uid => .lit (match u with | some s => .str s | none => .undef)
  | e => e

/-- The value of an expression. -/
def Ex.eval (ρ : Env) : Ex → Val
  | .lit v => v
  | .var n => ρ.val n
  | .uid => .undef

/-- The text of a text sequence (sec-text-sequences): static text is a literal. -/
def textOf (ρ : Env) (ps : List Ex) : Str := ps.flatMap fun e => (e.eval ρ).text

/-! ## Templates -/

/-- An attribute of an element: a static one, one with an expression value, a spread attribute. -/
inductive Attr where
  | stat (k s : Str)
  | dyn (k : Str) (e : Ex)
  | spread (n : Str)
deriving Repr, DecidableEq, Inhabited

/-- `Ex.res` of the expression of an attribute. -/
def Attr.res (u : Option Str) : Attr → Attr
  | .dyn k e => .dyn k (e.res u)
  | a => a

/-- The kinds of callbacks of hydrate.effects. -/
inductive CbK where
  | effect
  | onMount
  | action
  | attachment
deriving Repr, DecidableEq, Inhabited

/-- A callback that a flush runs: its kind, its name, and the node that an action or an attachment
    receives. -/
structure Cb where
  kind : CbK
  name : Str
  node : Option Nat
deriving Repr, DecidableEq, Inhabited

/-- A template: a text sequence; an element with its attributes, its actions (`false`) and
    attachments (`true`) in source order, and its content; an `{@html}` tag; an `{#if}` block whose condition is a variable; a
    component instance, with its name, whether its script calls `$props.id()`, the `$effect`s
    (`false`) and `onMount` calls (`true`) of its script, and its template. -/
inductive Tm where
  | text (ps : List Ex)
  | el (tag : Str) (as : List Attr) (use : List (Bool × Str)) (kids : List Tm)
  | html (e : Ex)
  | ifb (n : Str) (a b : List Tm)
  | comp (name : Str) (id : Bool) (effs : List (Bool × Str)) (body : List Tm)

/-- Whether a node is a text sequence. -/
def Tm.isText : Tm → Bool
  | .text _ => true
  | _ => false

/-- Whether a fragment starts with a text sequence. -/
def startsText : List Tm → Bool
  | t :: _ => t.isText
  | [] => false

mutual
/-- A text sequence is maximal: no two of them are adjacent (sec-text-sequences). -/
def Tm.wf : Tm → Bool
  | .text _ => true
  | .el _ _ _ kids => wfL kids
  | .html _ => true
  | .ifb _ a b => wfL a && wfL b
  | .comp _ _ _ body => wfL body
/-- `Tm.wf` of each node of a fragment, and no adjacent text sequences. -/
def wfL : List Tm → Bool
  | [] => true
  | t :: ts => t.wf && !(t.isText && startsText ts) && wfL ts
end

/-! ## Elements -/

/-- The state of an element: its content attributes, and the `value` and `checked` properties. -/
structure ElSt where
  attrs : List (Str × Str) := []
  value : Str := []
  checked : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- `input` -/
def inputTag : Str := "input".toList
/-- `textarea` -/
def textareaTag : Str := "textarea".toList
/-- Whether the `value` attribute of an element is applied to its `value` property: of an `input`
    (attr.runtime.value-property) and of a `textarea` (sec-applyattribute). -/
def hasValue (tag : Str) : Prop := tag = inputTag ∨ tag = textareaTag
instance (tag : Str) : Decidable (hasValue tag) := inferInstanceAs (Decidable (_ ∨ _))
/-- `class` -/
def classKey : Str := "class".toList
/-- `value` -/
def valueKey : Str := "value".toList
/-- `checked` -/
def checkedKey : Str := "checked".toList

/-- Sets a property of an object: in place, or at the end. -/
def upsert (l : List (Str × Val)) (a : Str × Val) : List (Str × Val) :=
  if l.any (fun b => b.1 == a.1) then l.map (fun b => if b.1 = a.1 then a else b) else l ++ [a]

/-- Whether the attributes contain a spread attribute. -/
def hasSpread (as : List Attr) : Bool := as.any fun | .spread _ => true | _ => false

/-- The names and values that an attribute gives. -/
def Attr.vals (ρ : Env) : Attr → List (Str × Val)
  | .stat k s => [(k, .str s)]
  | .dyn k e => [(k, e.eval ρ)]
  | .spread n => ρ.obj n

/-- Whether hydration leaves an attribute to the server: a static attribute of an element without
    spread attributes (sec-hydration-repairs: the static parts are not compared). -/
def Attr.trusted (as : List Attr) : Attr → Bool
  | .stat _ _ => !hasSpread as
  | _ => false

/-- The attributes that the client applies, in order, each name once, with the last value that it
    has in source order (sec-applyspreadattributes steps 1 and 2; without spread attributes no name
    occurs twice). When it hydrates (`hyd`), without the trusted ones. -/
def entries (hyd : Bool) (ρ : Env) (as : List Attr) : List (Str × Val) :=
  ((as.filter fun a => !(hyd && a.trusted as)).flatMap (Attr.vals ρ)).foldl upsert []

/-- The content attribute that a value gives, for an attribute that is not set as a property of an
    `input`: none for `undefined` and `null` (attr.runtime.nullish-removed); a boolean attribute is
    present when the value is truthy (attr.runtime.boolean) or, with spread attributes (`sp`), a
    String (attr.spread.boolean-string); no `class` attribute for the empty String
    (attr.class.nullish, attr.class.server); otherwise the value converted to a String. -/
def attrVal (sp : Bool) (k : Str) (v : Val) : Option Str :=
  if v.nullish then none
  else if isBooleanAttr (String.ofList k) then
    match sp, v with
    | true, .str s => some s
    | _, _ => if v.truthy then some [] else none
  else if k = classKey ∧ v.toStr = [] then none
  else some v.toStr

/-- Removes an attribute. -/
def removeAttr (as : List (Str × Str)) (k : Str) : List (Str × Str) := as.filter fun a => a.1 ≠ k

/-- The warnings of hydration that the model can give, by their code. -/
inductive Warn where
  | attributeChanged
  | htmlChanged
deriving Repr, DecidableEq, Inhabited

/-- Applies one attribute (sec-applyattribute, sec-applyspreadattributes step 6). When it hydrates
    (`hyd`), `src`, `srcset` and the `href` of a `link` keep the server value
    (attr.runtime.hydration-src), with a warning in development mode when the values differ
    (attr.runtime.hydration-src-warning; the model compares the Strings, not the URLs). -/
def applyOne (hyd dev : Bool) (tag : Str) (sp : Bool) (x : ElSt × List Warn) (a : Str × Val) :
    ElSt × List Warn :=
  if hasValue tag ∧ a.1 = valueKey then ({ x.1 with value := a.2.text }, x.2)
  else if tag = inputTag ∧ a.1 = checkedKey then ({ x.1 with checked := a.2.truthy }, x.2)
  else if hyd && keepsServerValue tag a.1 then
    (x.1, if dev && decide ((attrLookup a.1 x.1.attrs).getD [] ≠ a.2.text) then x.2 ++ [.attributeChanged] else x.2)
  else match attrVal sp a.1 a.2 with
    | some s => ({ x.1 with attrs := setAttrIn x.1.attrs a.1 s }, x.2)
    | none => ({ x.1 with attrs := removeAttr x.1.attrs a.1 }, x.2)

/-- Whether the `value` and `checked` content attributes that the server rendered are removed
    (attr.runtime.hydration-remove-defaults). -/
def dropsDefaults (tag : Str) (as : List Attr) : Bool :=
  decide (tag = inputTag) && as.any fun
    | .stat _ _ => false
    | .dyn k _ => k == valueKey || k == checkedKey
    | .spread _ => true

/-- Applies the attributes of an element to a claimed element (`hyd`) or to a new one. -/
def applyAll (hyd dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) : ElSt × List Warn :=
  let r := (entries hyd ρ as).foldl (applyOne hyd dev tag (hasSpread as)) (st, [])
  if hyd && dropsDefaults tag as then
    ({ r.1 with attrs := removeAttr (removeAttr r.1.attrs valueKey) checkedKey }, r.2)
  else r

/-- The element that parsing the start tag of the server output yields
    (sec-attribute-runtime-server): the `value` and `checked` properties of an `input` are those of
    its content attributes (HTML). The value of a `textarea` is its text (html.textarea.server), which
    is not modelled as a child: the client removes it (attr.runtime.hydration-remove-defaults). -/
def srvEl (ρ : Env) (tag : Str) (as : List Attr) : ElSt :=
  let l := (entries false ρ as).filterMap fun a => (attrVal (hasSpread as) a.1 a.2).map fun s => (a.1, s)
  if tag = inputTag then { attrs := l, value := (attrLookup valueKey l).getD [], checked := (attrLookup checkedKey l).isSome }
  else if tag = textareaTag then { attrs := removeAttr l valueKey, value := (attrLookup valueKey l).getD [] }
  else { attrs := l }

/-! ## Instances -/

/-- An instance of a template, with the nodes that it holds: a text with its one Text node; an
    element; an `{@html}` tag with the content that is shown and the last value; a block with the
    branch that is shown; a component instance with its identifier. -/
inductive IT where
  | text (id : Nat) (data : Str) (ps : List Ex)
  | el (id : Nat) (tag : Str) (st : ElSt) (as : List Attr) (use : List (Bool × Str)) (kids : List IT)
  | html (content value : Str)
  | ifb (b : Bool) (kids : List IT)
  | comp (name : Str) (uid : Option Str) (effs : List (Bool × Str)) (kids : List IT)

/-- A hydration marker (sec-hydration-markers): the start and the end of the root; of a block or a
    component instance, with the branch that the server rendered; the identifier of an instance; the
    start of the content of an `{@html}` tag, with the value in development mode, and its end. -/
inductive Mk where
  | openR
  | closeR
  | openIf (b : Bool)
  | openC
  | closeB
  | uid (u : Str)
  | openH (v : Option Str)
  | closeH
deriving Repr, DecidableEq

/-- A node of the target: a Text node, an element, a marker (a comment), or the nodes that parsing
    a non-empty `{@html}` value gives, as one. -/
inductive DN where
  | text (id : Nat) (d : Str)
  | el (id : Nat) (tag : Str) (st : ElSt) (kids : List DN)
  | mk (m : Mk)
  | raw (s : Str)

/-- The state of a runtime: the next node, the next identifier of `$props.id()`, the instance
    scripts that ran, each with its identifier, the callbacks that wait for a flush, those that ran,
    and the warnings. -/
structure S where
  nextN : Nat := 0
  nextU : Nat := 1
  scripts : List (Str × Option Str) := []
  queue : List Cb := []
  ran : List Cb := []
  warns : List Warn := []
deriving Repr

/-- The callbacks of the actions and attachments of the element `i`. -/
def useCbs (i : Nat) (use : List (Bool × Str)) : List Cb :=
  use.map fun x => ⟨if x.1 then .attachment else .action, x.2, some i⟩

/-- The callbacks of an instance script. -/
def effCbs (effs : List (Bool × Str)) : List Cb :=
  effs.map fun x => ⟨if x.1 then .onMount else .effect, x.2, none⟩

/-! ## The server -/

mutual
/-- Server rendering of a node with the values `σ` (sec-server-rendering), in an instance with the
    identifier `u`. The value of `$props.id()` is the prefix `pre`, `s` and a number that is new in
    the render (props.id.server-unique). No callback is queued. -/
def srv (σ : Env) (pre : Str) (u : Option Str) : Tm → S → S × IT
  | .text ps, s =>
    let ps := ps.map (Ex.res u)
    ({ s with nextN := s.nextN + 1 }, .text s.nextN (textOf σ ps) ps)
  | .el tag as use kids, s =>
    let as := as.map (Attr.res u)
    let r := srvL σ pre u kids { s with nextN := s.nextN + 1 }
    (r.1, .el s.nextN tag (srvEl σ tag as) as use r.2)
  | .html e, s => let v := ((e.res u).eval σ).text; (s, .html v v)
  | .ifb n a b, s =>
    let c := (σ.val n).truthy
    let r := if c then srvL σ pre u a s else srvL σ pre u b s
    (r.1, .ifb c r.2)
  | .comp name id effs body, s =>
    let u' := if id then some (pre ++ 's' :: (toString s.nextU).toList) else none
    let r := srvL σ pre u' body
      { s with nextU := if id then s.nextU + 1 else s.nextU, scripts := s.scripts ++ [(name, u')] }
    (r.1, .comp name u' effs r.2)

/-- `srv` of each node, in order. -/
def srvL (σ : Env) (pre : Str) (u : Option Str) : List Tm → S → S × List IT
  | [], s => (s, [])
  | t :: ts, s =>
    let a := srv σ pre u t s
    let b := srvL σ pre u ts a.1
    (b.1, a.2 :: b.2)
end

mutual
/-- The nodes of the server output of an instance, after parsing: an empty text has no node
    (markup.expression-tag.server); the server writes the value of an `{@html}` tag into its marker
    in development mode (`dev`), and the identifier of an instance that has one. -/
def ser (dev : Bool) : IT → List DN
  | .text i d _ => if d.isEmpty then [] else [.text i d]
  | .el i tag st _ _ kids => [.el i tag st (serL dev kids)]
  | .html c v => .mk (.openH (if dev then some v else none)) :: (if c.isEmpty then [] else [.raw c]) ++ [.mk .closeH]
  | .ifb b kids => .mk (.openIf b) :: serL dev kids ++ [.mk .closeB]
  | .comp _ u _ kids =>
    .mk .openC :: (match u with | some u => [.mk (.uid u)] | none => []) ++ serL dev kids ++ [.mk .closeB]

/-- `ser` of each instance, in order. -/
def serL (dev : Bool) : List IT → List DN
  | [] => []
  | t :: ts => ser dev t ++ serL dev ts
end

/-! ## The client -/

/-- The number of UTF-16 code units of a text: the length of a Text node (DOM). -/
def u16len (s : Str) : Nat := (SvelteRender.Pkg09ControlFlow05.units s).length

/-- The length from which the first of several Text nodes marks a text that the parser split
    (hydrate.text.split). -/
def splitLen : Nat := 65536

/-- The siblings after the consecutive Text nodes at the start. -/
def dropTexts : List DN → List DN
  | .text _ _ :: rest => dropTexts rest
  | ns => ns

/-- The siblings after the end marker of the current block, `d` blocks deep: the server content that
    hydration removes (if.hydrate.mismatch). -/
def skip : Nat → List DN → Option (List DN)
  | _, [] => none
  | d, .mk (.openIf _) :: rest => skip (d + 1) rest
  | d, .mk .openC :: rest => skip (d + 1) rest
  | 0, .mk .closeB :: rest => some rest
  | d + 1, .mk .closeB :: rest => skip d rest
  | d, _ :: rest => skip d rest

/-- The cursor: `none` when nodes are created, otherwise the siblings not yet claimed. -/
abbrev Cur := Option (List DN)

/-- The state after an instantiation, and its result: `none` is a hydration mismatch
    (sec-hydration-mismatch). -/
abbrev Res (α : Type) := S × Option α

/-- Sequence. -/
def bindR {α β : Type} (x : Res α) (f : α → S → Res β) : Res β :=
  match x with
  | (s, some a) => f a s
  | (s, none) => (s, none)

/-- What `$props.id()` returns, and the cursor after it (sec-props-id): the identifier of the marker at
    the cursor (props.id.hydration), or a new one, `c` and a number. -/
def claimUid (c : Cur) (s : S) : S × Str × Cur :=
  match c with
  | some (.mk (.uid u) :: rest) => (s, u, some rest)
  | _ => ({ s with nextU := s.nextU + 1 }, 'c' :: (toString s.nextU).toList, c)

/-- The start of the content of a component instance: the cursor after the start marker. -/
def openComp : Cur → Option Cur
  | none => some none
  | some (.mk .openC :: rest) => some (some rest)
  | _ => none

/-- The end of the content of a block or a component instance: the cursor after the end marker. -/
def closeBlock : Cur → Option Cur
  | none => some none
  | some (.mk .closeB :: rest) => some (some rest)
  | _ => none

/-- Claims the content of an `{@html}` tag: the content that the server rendered, the value that it
    recorded, and the cursor after the end marker. -/
def claimHtml : List DN → Option (Str × Option Str × List DN)
  | .mk (.openH v) :: .raw s :: .mk .closeH :: rest => some (s, v, rest)
  | .mk (.openH v) :: .mk .closeH :: rest => some ([], v, rest)
  | _ => none

mutual
/-- Instantiates a node on the client with the values `ρ`, in an instance with the identifier `u`;
    `dev` is development mode (sec-hydrateroot step 2, sec-hydration-repairs):

    * a text claims the Text node at the cursor, and the Text nodes after it when the first has at
      least `splitLen` code units (hydrate.text.split), and sets its data (hydrate.text.repair); when
      there is none, the server text was empty and a node is created;
    * an element claims an element, applies its attributes (hydrate.attribute.repair), claims all its
      children, and queues its actions and attachments;
    * an `{@html}` tag keeps the content of the server (hydrate.html.kept) and warns when both sides
      are in development mode and the values differ;
    * a block claims its content when the server rendered the same branch, and otherwise removes the
      server content and creates its own (if.hydrate.mismatch);
    * a component instance takes its identifier (`claimUid`), runs its script, instantiates its
      template and queues the callbacks of its script (sec-instantiatecomponent step 4). -/
def inst (ρ : Env) (dev : Bool) (u : Option Str) : Tm → Cur → S → Res (IT × Cur)
  | .text ps, c, s =>
    let ps := ps.map (Ex.res u)
    match c with
    | some (.text i d :: rest) =>
      (s, some (.text i (textOf ρ ps) ps, some (if splitLen ≤ u16len d then dropTexts rest else rest)))
    | _ => ({ s with nextN := s.nextN + 1 }, some (.text s.nextN (textOf ρ ps) ps, c))
  | .el tag as use kids, c, s =>
    let as := as.map (Attr.res u)
    match c with
    | none =>
      bindR (instL ρ dev u kids none { s with nextN := s.nextN + 1 }) fun a s' =>
        ({ s' with queue := s'.queue ++ useCbs s.nextN use },
          some (.el s.nextN tag (applyAll false dev ρ tag as {}).1 as use a.1, none))
    | some (.el i t st ks :: rest) =>
      let r := applyAll true dev ρ t as st
      bindR (instL ρ dev u kids (some ks) { s with warns := s.warns ++ r.2 }) fun a s' =>
        match a.2 with
        | some [] => ({ s' with queue := s'.queue ++ useCbs i use }, some (.el i t r.1 as use a.1, some rest))
        | _ => (s', none)
    | _ => (s, none)
  | .html e, c, s =>
    let v := ((e.res u).eval ρ).text
    match c with
    | none => (s, some (.html v v, none))
    | some ns =>
      match claimHtml ns with
      | none => (s, none)
      | some (content, w, rest) =>
        ({ s with warns := s.warns ++ (match w with
            | some w => if dev && decide (w ≠ v) then [.htmlChanged] else []
            | none => []) },
          some (.html content v, some rest))
  | .ifb n a b, c, s =>
    let cond := (ρ.val n).truthy
    match c with
    | none =>
      bindR (if cond then instL ρ dev u a none s else instL ρ dev u b none s) fun r s' =>
        (s', some (.ifb cond r.1, none))
    | some (.mk (.openIf sb) :: rest) =>
      if sb = cond then
        bindR (if cond then instL ρ dev u a (some rest) s else instL ρ dev u b (some rest) s) fun r s' =>
          (s', (closeBlock r.2).map fun c' => (.ifb cond r.1, c'))
      else
        match skip 0 rest with
        | none => (s, none)
        | some rest' =>
          bindR (if cond then instL ρ dev u a none s else instL ρ dev u b none s) fun r s' =>
            (s', some (.ifb cond r.1, some rest'))
    | _ => (s, none)
  | .comp name id effs body, c, s =>
    match openComp c with
    | none => (s, none)
    | some c1 =>
      let x : S × Option Str × Cur :=
        if id then (let y := claimUid c1 s; (y.1, some y.2.1, y.2.2)) else (s, none, c1)
      bindR (instL ρ dev x.2.1 body x.2.2 { x.1 with scripts := x.1.scripts ++ [(name, x.2.1)] }) fun a s' =>
        ({ s' with queue := s'.queue ++ effCbs effs },
          (closeBlock a.2).map fun c' => (.comp name x.2.1 effs a.1, c'))

/-- `inst` of each node, in order. -/
def instL (ρ : Env) (dev : Bool) (u : Option Str) : List Tm → Cur → S → Res (List IT × Cur)
  | [], c, s => (s, some ([], c))
  | t :: ts, c, s =>
    bindR (inst ρ dev u t c s) fun a s1 =>
      bindR (instL ρ dev u ts a.2 s1) fun b s2 => (s2, some (a.1 :: b.1, b.2))
end

/-! ## render, mount, hydrate, flush -/

/-- The root component (sec-mount): the fields of `Tm.comp`. -/
structure Root where
  name : Str := "root".toList
  id : Bool := false
  effs : List (Bool × Str) := []
  body : List Tm

/-- The root as a component instance. -/
def Root.tm (r : Root) : Tm := .comp r.name r.id r.effs r.body

/-- The server output of a root (sec-server-rendering): its instance on the server. -/
def render (σ : Env) (pre : Str) (r : Root) (s : S) : S × IT := srv σ pre none r.tm s

/-- The nodes of the `body` of a server output in a target. -/
def output (dev : Bool) (it : IT) : List DN := .mk .openR :: ser dev it ++ [.mk .closeR]

/-- A mounted or hydrated root: the instance, the state of the runtime, and the nodes of the target
    before and after the instance. -/
structure App where
  root : IT
  s : S
  before : List DN := []
  after : List DN := []

/-- `mount` into an empty target (sec-mount). -/
def mount (ρ : Env) (dev : Bool) (r : Root) (s : S) : Option App :=
  match inst ρ dev none r.tm none s with
  | (s', some a) => some { root := a.1, s := s' }
  | _ => none

/-- The nodes before the start marker of the root, and those after it (sec-hydrate step 2). -/
def findStart : List DN → Option (List DN × List DN)
  | [] => none
  | .mk .openR :: rest => some ([], rest)
  | n :: rest => (findStart rest).map fun r => (n :: r.1, r.2)

/-- HydrateRoot (sec-hydrateroot) over the children of the target: `none` is a hydration mismatch or
    a target without a server output, which package 18-ssr-hydration-04 continues with the recovery. -/
def hydrate (ρ : Env) (dev : Bool) (r : Root) (target : List DN) (s : S) : Option App :=
  match findStart target with
  | none => none
  | some (before, rest) =>
    match inst ρ dev none r.tm (some rest) s with
    | (s', some (it, some (.mk .closeR :: after))) => some { root := it, s := s', before := before, after := after }
    | _ => none

/-- `flushSync()` after `mount` or `hydrate` (sec-flush, sec-runusereffects): the callbacks that wait
    run, in the order in which their effects were created. -/
def flush (x : App) : App := { x with s := { x.s with ran := x.s.ran ++ x.s.queue, queue := [] } }

mutual
/-- The run of the `render` effects of the texts after the values changed to `ρ`
    (markup.expression-tag.update). The other effects are in `FullUpdate.lean`. -/
def IT.upd (ρ : Env) : IT → IT
  | .text i _ ps => .text i (textOf ρ ps) ps
  | .el i tag st as use kids => .el i tag st as use (updL ρ kids)
  | .html c v => .html c v
  | .ifb b kids => .ifb b (updL ρ kids)
  | .comp n u effs kids => .comp n u effs (updL ρ kids)
/-- `IT.upd` of each instance. -/
def updL (ρ : Env) : List IT → List IT
  | [] => []
  | t :: ts => t.upd ρ :: updL ρ ts
end

/-- A change of the values, and the flush. -/
def App.update (ρ : Env) (x : App) : App := { x with root := x.root.upd ρ }

/-! ## Split texts -/

/-- `Split a b`: the nodes `b` are the nodes `a`, except that a text may be several consecutive Text
    nodes, of which the first has at least `splitLen` code units and keeps the identity
    (hydrate.text.split). -/
inductive Split : List DN → List DN → Prop
  | nil : Split [] []
  | text (i : Nat) (d0 : Str) (xs : List (Nat × Str)) {a b : List DN}
      (h : xs = [] ∨ splitLen ≤ u16len d0) (r : Split a b) :
      Split (.text i (d0 ++ xs.flatMap (·.2)) :: a) (.text i d0 :: xs.map (fun x => .text x.1 x.2) ++ b)
  | el (i : Nat) (tag : Str) (st : ElSt) {ks ks' a b : List DN} (k : Split ks ks') (r : Split a b) :
      Split (.el i tag st ks :: a) (.el i tag st ks' :: b)
  | mk (m : Mk) {a b : List DN} (r : Split a b) : Split (.mk m :: a) (.mk m :: b)
  | raw (s : Str) {a b : List DN} (r : Split a b) : Split (.raw s :: a) (.raw s :: b)

/-! ## Places -/

/-- The position of a branch in a path: 0 for the first one, 1 for the other. -/
def branchIx (b : Bool) : Nat := if b then 0 else 1

mutual
/-- The instance at a path: the position of the child at each level; in a block, first the branch
    (0 for the first one, 1 for the other). Two instances of one template have the same node of the
    template at a path. -/
def IT.at_ : IT → List Nat → Option IT
  | t, [] => some t
  | .el _ _ _ _ _ kids, p => atL kids p
  | .ifb b kids, c :: p => if c = branchIx b then atL kids p else none
  | .comp _ _ _ kids, p => atL kids p
  | _, _ => none
/-- The instance at a path that starts with a position in a list. -/
def atL : List IT → List Nat → Option IT
  | [], _ => none
  | _ :: _, [] => none
  | t :: _, 0 :: p => t.at_ p
  | _ :: ts, (n + 1) :: p => atL ts (n :: p)
end

mutual
/-- The callbacks of an instance with the path of the instance or element that has them, in tree
    order: those of the content first (use.order.tree, effect.order.component). -/
def IT.cbs (p : List Nat) : IT → List (List Nat × Cb)
  | .text _ _ _ => []
  | .el i _ _ _ use kids => cbsL p 0 kids ++ (useCbs i use).map (p, ·)
  | .html _ _ => []
  | .ifb b kids => cbsL (p ++ [branchIx b]) 0 kids
  | .comp _ _ effs kids => cbsL p 0 kids ++ (effCbs effs).map (p, ·)
/-- `IT.cbs` of each instance, the first at position `n`. -/
def cbsL (p : List Nat) (n : Nat) : List IT → List (List Nat × Cb)
  | [] => []
  | t :: ts => t.cbs (p ++ [n]) ++ cbsL p (n + 1) ts
end

mutual
/-- The callbacks that the template `t` at the path `p` has with the values `ρ`, with their paths,
    in the order of use.order.tree and effect.order.component. -/
def Tm.cbs (ρ : Env) (p : List Nat) : Tm → List (List Nat × CbK × Str)
  | .text _ => []
  | .el _ _ use kids => tcbsL ρ p 0 kids ++ use.map fun x => (p, if x.1 then .attachment else .action, x.2)
  | .html _ => []
  | .ifb n a b => if (ρ.val n).truthy then tcbsL ρ (p ++ [0]) 0 a else tcbsL ρ (p ++ [1]) 0 b
  | .comp _ _ effs body => tcbsL ρ p 0 body ++ effs.map fun x => (p, if x.1 then .onMount else .effect, x.2)
/-- `Tm.cbs` of each node, the first at position `n`. -/
def tcbsL (ρ : Env) (p : List Nat) (n : Nat) : List Tm → List (List Nat × CbK × Str)
  | [] => []
  | t :: ts => t.cbs ρ (p ++ [n]) ++ tcbsL ρ p (n + 1) ts
end

end SvelteSSR.Pkg18SsrHydration05
