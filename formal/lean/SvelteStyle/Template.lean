/-
  Annex D.8 (SvelteStyle): the template of a component as the selector analysis sees it
  (sec-css-analysis-template), the possible values of attributes (sec-possibleattributevalues),
  and a concrete render of a template (the one the executable and the generated tests use).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Dom

namespace SvelteStyle

open Lean (ToJson FromJson)

/-- The forms of an attribute expression that Gather inspects (sec-possibleattributevalues): a
    literal (with ToString of its value), a conditional expression (its two branches), `a && b`,
    `a || b` and `a ?? b`, an array expression, an object expression (its keys when every property
    is a non-computed property whose key is an identifier or a literal, `none` otherwise), and any
    other expression. JavaScript is not formalized: the value an expression has at runtime is a
    parameter of the semantics (`AttrOracle`). -/
inductive GExpr where
  | lit (s : String)
  | cond (a b : GExpr)
  | and_ (a b : GExpr)
  | or_ (a b : GExpr)
  | arr (xs : List GExpr)
  | obj (keys : Option (List String))
  | other
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A chunk of an attribute value: text, or an expression tag with the expression's form and the
    String value it has in the concrete render (`rt`, ignored by the analysis)
    (sec-attributes, sec-possibleattributevalues). -/
inductive Chunk where
  | text (s : String)
  | expr (g : GExpr) (rt : String)
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- The value of an attribute: none (a boolean attribute), a single text, or chunks
    (sec-attributes). -/
inductive AVal where
  | none
  | text (s : String)
  | chunks (cs : List Chunk)
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- An attribute or directive of an element, as AttributeMightMatch sees it
    (sec-attributemightmatch): an attribute, a `class:` directive (with whether it is on in the
    concrete render), a `style:` directive, a `bind:` directive, a spread attribute (with the
    attributes it sets in the concrete render). -/
inductive Attr where
  | attr (name : String) (v : AVal)
  | classDir (name : String) (on : Bool)
  | styleDir (name : String)
  | bind (name : String)
  | spread (rt : List (String × String))
deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A node of the template (sec-css-analysis-template): a regular element (with an id, unique in
    the template, by which the analysis marks it as scoped); a `svelte:element` (with the tag it
    has in the concrete render, `none` when it renders nothing); a block with alternative fragments,
    of which at most one is shown (`if`, `await`, `key`; an absent fragment is `none`); an each
    block with its body and its optional `{:else}` fragment; a component with its children; an
    `{@html ...}` tag; text (including expression tags). The fields `pick` and `count` choose the
    concrete render: the index of the fragment shown (none if out of range) and the number of
    iterations; the analysis ignores them. `root` is the root fragment of the template. -/
inductive Node where
  | el (id : Nat) (tag : String) (attrs : List Attr) (kids : List Node)
  | dyn (id : Nat) (rt : Option String) (attrs : List Attr) (kids : List Node)
  | cond (frags : List (Option (List Node))) (pick : Nat)
  | each (body : List Node) (alt : Option (List Node)) (count : Nat)
  | comp (kids : List Node)
  | html
  | text
  | root (kids : List Node)
deriving Repr, Inhabited, ToJson, FromJson

/-- The fragments of a node, in the order of NestedSiblings (sec-possibleelementsiblings). -/
def Node.frags : Node → List (Option (List Node))
  | .el _ _ _ k => [some k]
  | .dyn _ _ _ k => [some k]
  | .cond fs _ => fs
  | .each b a _ => [some b, a]
  | .comp k => [some k]
  | .root k => [some k]
  | _ => []

/-- The fragment `i` of a node (empty if absent) (sec-possibleelementsiblings). -/
def Node.frag (n : Node) (i : Nat) : List Node := ((n.frags[i]?).getD none).getD []

/-- The node is a regular element or a `svelte:element` (sec-css-analysis-template). -/
def Node.isElement : Node → Bool
  | .el .. | .dyn .. => true
  | _ => false

/-- The node is an if, each, await or key block (sec-possibleelementsiblings). -/
def Node.isBlock : Node → Bool
  | .cond .. | .each .. => true
  | _ => false

/-- The id of an element (sec-css-scoped-elements). -/
def Node.elemId? : Node → Option Nat
  | .el i _ _ _ | .dyn i _ _ _ => some i
  | _ => none

/-- The attributes of an element (sec-attributemightmatch). -/
def Node.attrs : Node → List Attr
  | .el _ _ a _ | .dyn _ _ a _ => a
  | _ => []

/-! ## Contexts -/

/-- A level of the context of a node in the template: the node that owns the fragment, the index
    of the fragment among the owner's fragments, and the index of the node in the fragment
    (sec-css-analysis-template). -/
structure TFrame where
  owner : Node
  fi : Nat
  idx : Nat
deriving Repr, Inhabited

/-- The nodes of the fragment of a level (sec-css-analysis-template). -/
def TFrame.nodes (f : TFrame) : List Node := f.owner.frag f.fi

/-- The preceding siblings in the fragment, nearest first (sec-possibleelementsiblings). -/
def TFrame.before (f : TFrame) : List Node := (f.nodes.take f.idx).reverse

/-- The following siblings in the fragment, nearest first (sec-possibleelementsiblings). -/
def TFrame.after (f : TFrame) : List Node := f.nodes.drop (f.idx + 1)

/-- A node of the template with its context (its path, innermost level first); the outermost
    level is that of the `root` node (sec-css-analysis-template). -/
structure TRef where
  node : Node
  ctx : List TFrame
deriving Repr, Inhabited

mutual

/-- The elements of the template inside a node with the context `c`, in document order, with
    their contexts (sec-css-analysis-template: all `RegularElement` and `svelte:element` nodes, in
    any position). -/
def nodeElems (c : List TFrame) : Node → List TRef
  | n@(.el _ _ _ k) => ⟨n, c⟩ :: fragElems n 0 c 0 k
  | n@(.dyn _ _ _ k) => ⟨n, c⟩ :: fragElems n 0 c 0 k
  | n@(.cond fs _) => fragsElems n c 0 fs
  | n@(.each b a _) => fragElems n 0 c 0 b ++ optElems n c 1 a
  | n@(.comp k) => fragElems n 0 c 0 k
  | n@(.root k) => fragElems n 0 c 0 k
  | _ => []

/-- The elements inside the fragments `fs` of `n`, the first one at index `i`
    (sec-css-analysis-template). -/
def fragsElems (n : Node) (c : List TFrame) (i : Nat) : List (Option (List Node)) → List TRef
  | [] => []
  | f :: fs => optElems n c i f ++ fragsElems n c (i + 1) fs

/-- The elements inside the optional fragment `i` of `n` (sec-css-analysis-template). -/
def optElems (n : Node) (c : List TFrame) (i : Nat) : Option (List Node) → List TRef
  | none => []
  | some f => fragElems n i c 0 f

/-- The elements inside the nodes `ns` of fragment `fi` of `owner`, the first at index `j`
    (sec-css-analysis-template). -/
def fragElems (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) : List Node → List TRef
  | [] => []
  | m :: ms => nodeElems (⟨owner, fi, j⟩ :: c) m ++ fragElems owner fi c (j + 1) ms

end

/-- The analyzed elements of a template (sec-css-analysis-template). -/
def elements (t : List Node) : List TRef := nodeElems [] (.root t)

/-- The element parent of a node (sec-css-analysis-template): its nearest ancestor that is an
    element. -/
def elementParent? : List TFrame → Option TRef
  | [] => none
  | f :: rest => if f.owner.isElement then some ⟨f.owner, rest⟩ else elementParent? rest

/-! ## Possible values of attributes -/

/-- Union of two finite sets of strings, `none` standing for unknown
    (sec-possibleattributevalues). -/
def unionV : Option (List String) → Option (List String) → Option (List String)
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- Gather(e, isClass, nested) (sec-possibleattributevalues). -/
def gather (isClass nested : Bool) : GExpr → Option (List String)
  | .lit s => some [s]
  | .cond a b => unionV (gather isClass nested a) (gather isClass nested b)
  | .and_ a b =>
    let falsy : List String :=
      if isClass && nested then []
      else match gather isClass nested a with
        | none => ["", "false", "NaN", "0"]
        | some l => if l.contains "" then [""] else []
    unionV (some falsy) (gather isClass nested b)
  | .or_ a b => unionV (gather isClass nested a) (gather isClass nested b)
  | .arr xs =>
    if isClass then xs.attach.foldl (fun acc ⟨x, _⟩ => unionV acc (gather isClass true x)) (some [])
    else none
  | .obj keys => if isClass then keys else none
  | .other => none

/-- The possible values of a chunk (sec-possibleattributevalues): a text chunk has its text as its
    only possible value; duplicates are removed. -/
def chunkValues (isClass : Bool) : Chunk → Option (List String)
  | .text s => some [s]
  | .expr g _ => (gather isClass false g).map List.eraseDups

/-- Starts with white space (sec-possibleattributevalues). -/
def startsWs (s : String) : Bool := match s.toList with | c :: _ => isWs c | [] => false

/-- Ends with white space (sec-possibleattributevalues). -/
def endsWs (s : String) : Bool := match s.toList.getLast? with | some c => isWs c | none => false

/-- One step of PossibleAttributeValues (step 2 of sec-possibleattributevalues): the set
    `possible` and the list `prev` after a chunk with possible values `cur`, or `none` for
    unknown. -/
def pavStep (possible prev : List String) (cur : List String) :
    Option (List String × List String) :=
  let ws := cur.filter startsWs
  let rest := cur.filter (!startsWs ·)
  if !prev.isEmpty && !rest.isEmpty then
    let possible := if ws.isEmpty then possible else possible ++ prev
    let prev := prev.flatMap (fun p => rest.map (p ++ ·))
    let possible := possible ++ ws.filter endsWs
    let prev := prev ++ ws.filter (!endsWs ·)
    let prev := if ws.any endsWs then prev ++ [" "] else prev
    some (possible, prev)
  else
    let (possible, prev) := if prev.isEmpty then (possible, prev) else (possible ++ prev, [])
    let possible := possible ++ cur.filter endsWs
    let prev := prev ++ cur.filter (!endsWs ·)
    let prev := if prev.length < cur.length then prev ++ [" "] else prev
    if prev.length > 20 then none else some (possible, prev)

/-- PossibleAttributeValues(a) for the chunks of a value (sec-possibleattributevalues); `none` is
    unknown. -/
def possibleValues (isClass : Bool) (cs : List Chunk) : Option (List String) :=
  let r := cs.foldl (fun (acc : Option (List String × List String)) k =>
    match acc, chunkValues isClass k with
    | some (possible, prev), some cur => pavStep possible prev cur
    | _, _ => none) (some ([], []))
  r.map fun (possible, prev) => possible ++ prev

/-! ## The concrete render -/

/-- The String value of a chunk in the concrete render (sec-annex-d-style-executable). -/
def Chunk.rtValue : Chunk → String
  | .text s => s
  | .expr _ rt => rt

/-- The attributes of an element in the concrete render: each attribute with its value (`""` for
    a boolean attribute), the attributes of spread attributes, and the class tokens of `class:`
    directives (a directive that is on adds its class, one that is off removes it,
    sec-class-directive-runtime). Directives other than `class:` set no attribute in the concrete
    render (the generated tests do not use them). -/
def concreteAttrs (as : List Attr) : List (String × String) :=
  let base := as.filterMap fun
    | .attr n .none => some (n, "")
    | .attr n (.text s) => some (n, s)
    | .attr n (.chunks cs) => some (n, String.join (cs.map Chunk.rtValue))
    | _ => none
  let on := as.filterMap fun
    | .classDir n true => some n
    | _ => none
  let off := as.filterMap fun
    | .classDir n false => some n
    | _ => none
  let spread := as.flatMap fun
    | .spread kv => kv
    | _ => []
  let base := base.filter (fun (k, _) => !spread.any (ciEq ·.1 k)) ++ spread
  if on.isEmpty && off.isEmpty then base
  else
    let cls := (base.find? (fun (k, _) => ciEq k "class")).map (·.2)
    let toks := ((cls.map wsSplit).getD []).filter (fun t => !t.isEmpty && !off.contains t)
    let toks := toks ++ on.filter (!toks.contains ·)
    let v := String.intercalate " " toks
    if cls.isSome then base.map fun (k, w) => if ciEq k "class" then (k, v) else (k, w)
    else base ++ [("class", v)]

mutual

/-- The concrete render of a node: the element trees it produces at its level (blocks are
    transparent; a component renders its children in place; text and `{@html ...}` produce no
    element). Each element instance records its template node and context as its source
    (sec-annex-d-style-executable). -/
def renderNode (c : List TFrame) : Node → List (Tree TRef)
  | n@(.el _ tag as k) => [.mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFrag n 0 c 0 k)]
  | n@(.dyn _ (some tag) as k) => [.mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFrag n 0 c 0 k)]
  | .dyn _ none _ _ => []
  | n@(.cond fs pick) => renderPick n c 0 pick fs
  | n@(.each b a count) =>
    if count = 0 then renderOpt n c 1 a
    else (List.range count).flatMap fun _ => renderFrag n 0 c 0 b
  | n@(.comp k) => renderFrag n 0 c 0 k
  | n@(.root k) => renderFrag n 0 c 0 k
  | _ => []

/-- The render of the fragment `pick` of the fragments `fs` of `n`, the first at index `i`
    (sec-annex-d-style-executable). -/
def renderPick (n : Node) (c : List TFrame) (i pick : Nat) : List (Option (List Node)) → List (Tree TRef)
  | [] => []
  | f :: fs => if i = pick then renderOpt n c i f else renderPick n c (i + 1) pick fs

/-- The render of an optional fragment `fi` of `n` (sec-annex-d-style-executable). -/
def renderOpt (n : Node) (c : List TFrame) (fi : Nat) : Option (List Node) → List (Tree TRef)
  | none => []
  | some f => renderFrag n fi c 0 f

/-- The render of the nodes `ns` of fragment `fi` of `owner`, the first at index `j`
    (sec-annex-d-style-executable). -/
def renderFrag (owner : Node) (fi : Nat) (c : List TFrame) (j : Nat) : List Node → List (Tree TRef)
  | [] => []
  | m :: ms => renderNode (⟨owner, fi, j⟩ :: c) m ++ renderFrag owner fi c (j + 1) ms

end

end SvelteStyle
