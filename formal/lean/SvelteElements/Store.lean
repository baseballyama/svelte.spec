/-
  Annex D.12 (SvelteElements): the node store, the reference model of the renderer contract.

  The renderer interface of sec-renderer-objects describes "a tree of nodes in which each node
  has at most one parent, and in which children are ordered". This file makes that description
  a definition: a `Store N V` maps node handles of a type `N` to records (kind, ordered children,
  parent), and every operation of the table of sec-renderer-objects is a function on stores.
  `SvelteElements/Renderer.lean` states the contract of a renderer as a simulation of these
  functions, and the DOM renderer is the store itself.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-store).
-/

namespace SvelteElements

/-- The node kinds that `getNodeType` returns (sec-renderer-objects, sec-custom-renderers-terms):
    fragment, element, text, comment. -/
inductive NodeType where
  | fragment
  | element
  | text
  | comment
deriving DecidableEq, Repr, Inhabited

/-- The content of a node of a renderer (sec-renderer-objects): a fragment; an element with its
    name, exactly as passed to `createElement` (renderer.tree.elements), and its attributes, with
    the values as the implementation passed them (renderer.attr.value-as-is); a text node with
    its text; a comment with its data. -/
inductive Kind (V : Type) where
  | fragment
  | element (name : String) (attrs : List (String × V))
  | text (data : String)
  | comment (data : String)

/-- The node type of a kind (`getNodeType`, sec-renderer-objects). -/
def Kind.type {V : Type} : Kind V → NodeType
  | .fragment => .fragment
  | .element _ _ => .element
  | .text _ => .text
  | .comment _ => .comment

/-- `setAttribute` on an attribute list (sec-renderer-objects, sec-custom-renderer-attributes):
    the value of an existing attribute is replaced in place, a new one is appended. -/
def setAttr {V : Type} (k : String) (v : V) : List (String × V) → List (String × V)
  | [] => [(k, v)]
  | (k', v') :: as => if k' = k then (k, v) :: as else (k', v') :: setAttr k v as

/-- `removeAttribute` on an attribute list (sec-renderer-objects). -/
def remAttr {V : Type} (k : String) : List (String × V) → List (String × V)
  | [] => []
  | (k', v') :: as => if k' = k then remAttr k as else (k', v') :: remAttr k as

/-- The value of an attribute, or none when it is not set (`getAttribute` and `hasAttribute`,
    sec-renderer-objects). -/
def getAttr {V : Type} (k : String) : List (String × V) → Option V
  | [] => none
  | (k', v') :: as => if k' = k then some v' else getAttr k as

/-- `setText` on a kind: the text of a text node (sec-renderer-objects: `setText` is called with
    a text node; any other kind is left as it is, and a call on it is not valid). -/
def Kind.withText {V : Type} (s : String) : Kind V → Kind V
  | .text _ => .text s
  | k => k

/-- `getText` on a kind (sec-renderer-objects). -/
def Kind.text? {V : Type} : Kind V → Option String
  | .text s => some s
  | .comment s => some s
  | _ => none

/-- `setAttribute` on a kind (sec-renderer-objects). -/
def Kind.withAttr {V : Type} (k : String) (v : V) : Kind V → Kind V
  | .element n as => .element n (setAttr k v as)
  | x => x

/-- `removeAttribute` on a kind (sec-renderer-objects). -/
def Kind.withoutAttr {V : Type} (k : String) : Kind V → Kind V
  | .element n as => .element n (remAttr k as)
  | x => x

/-- The attributes of a kind, none for a node that is not an element (sec-renderer-objects). -/
def Kind.attrs? {V : Type} : Kind V → Option (List (String × V))
  | .element _ as => some as
  | _ => none

/-- A node of a store: its kind, its children in order, and its parent (sec-renderer-objects:
    "a tree of nodes in which each node has at most one parent, and in which children are
    ordered"). -/
structure Rec (N V : Type) where
  kind : Kind V
  children : List N
  parent : Option N

/-- A store of nodes: the state of a renderer as the contract of sec-renderer-objects describes
    it, indexed by node handles (sec-annex-d-elements-store). -/
abbrev Store (N V : Type) := N → Option (Rec N V)

/-- The empty store (sec-annex-d-elements-store). -/
def Store.empty {N V : Type} : Store N V := fun _ => none

variable {N V : Type} [DecidableEq N]

/-- Change the record of one node (sec-annex-d-elements-store). -/
def Store.upd (st : Store N V) (n : N) (f : Rec N V → Rec N V) : Store N V :=
  fun m => if m = n then (st n).map f else st m

/-- A new node `n` of kind `k`, without parent and children: `createFragment`, `createElement`,
    `createText`, `createComment` (sec-renderer-objects). -/
def Store.alloc (st : Store N V) (n : N) (k : Kind V) : Store N V :=
  fun m => if m = n then some ⟨k, [], none⟩ else st m

/-- `setText(node, text)` (sec-renderer-objects, renderer.tree.text-update). -/
def Store.setText (st : Store N V) (n : N) (s : String) : Store N V :=
  st.upd n fun r => { r with kind := r.kind.withText s }

/-- `setAttribute(element, name, value)` (sec-renderer-objects, sec-custom-renderer-attributes). -/
def Store.setAttribute (st : Store N V) (n : N) (k : String) (v : V) : Store N V :=
  st.upd n fun r => { r with kind := r.kind.withAttr k v }

/-- `removeAttribute(element, name)` (sec-renderer-objects, renderer.attr.nullish). -/
def Store.removeAttribute (st : Store N V) (n : N) (k : String) : Store N V :=
  st.upd n fun r => { r with kind := r.kind.withoutAttr k }

/-- Remove the first occurrence of a node from a list of children (sec-annex-d-elements-store). -/
def eraseN (c : N) : List N → List N
  | [] => []
  | x :: xs => if x = c then xs else x :: eraseN c xs

/-- Insert `c` before the anchor `a` in a list of children, or at the end when the anchor is
    null (`insert(parent, node, anchor)`, sec-renderer-objects). An anchor that is not in the list
    is treated as null; valid calls (`okInsert`) never pass one. -/
def insBefore (c : N) (a : Option N) : List N → List N
  | [] => [c]
  | x :: xs => if some x = a then c :: x :: xs else x :: insBefore c a xs

/-- Detach a node from its parent, if it has one (the first step of `insert`, and `remove`,
    sec-renderer-objects: "a node that is already in a tree is moved"). -/
def Store.detach (st : Store N V) (c : N) : Store N V :=
  match st c with
  | some ⟨_, _, some p⟩ =>
    (st.upd p fun r => { r with children := eraseN c r.children }).upd c
      fun r => { r with parent := none }
  | _ => st

/-- `insert(parent, node, anchor)` for a node that is not a fragment (sec-renderer-objects): the
    node is detached from its parent, then inserted into `parent` before `anchor` (or at the
    end). -/
def Store.insert (st : Store N V) (p c : N) (a : Option N) : Store N V :=
  ((st.detach c).upd p fun r => { r with children := insBefore c a r.children }).upd c
    fun r => { r with parent := some p }

/-- `remove(node)` (sec-renderer-objects). -/
def Store.remove (st : Store N V) (c : N) : Store N V := st.detach c

/-- The node after `n` in a list of children (sec-annex-d-elements-store). -/
def nextAfter (n : N) : List N → Option N
  | [] => none
  | [_] => none
  | x :: y :: ys => if x = n then some y else nextAfter n (y :: ys)

/-- `getNextSibling(node)` (sec-renderer-objects). -/
def Store.nextSibling (st : Store N V) (n : N) : Option N :=
  match (st n).bind (·.parent) with
  | some p => (st p).bind fun r => nextAfter n r.children
  | none => none

/-! ## Valid calls

The table of sec-renderer-objects says with which arguments each method is called. The
contract of a renderer (`Lawful`) is required only for such calls. -/

/-- Whether node `n` exists with a kind of the given types (sec-renderer-objects, "Called
    with"). -/
def Store.hasType (st : Store N V) (n : N) (ts : List NodeType) : Bool :=
  match st n with
  | some r => ts.contains r.kind.type
  | none => false

/-- A valid `insert(parent, node, anchor)` (sec-renderer-objects): parent is an
    element-or-fragment, node is a node that is not a fragment and not the parent itself, and
    anchor is null or a child of parent other than node. Inserting a fragment, and an anchor
    equal to the node, are not modelled (sec-annex-d-elements-simplifications). -/
def Store.okInsert (st : Store N V) (p c : N) (a : Option N) : Bool :=
  st.hasType p [.element, .fragment] && st.hasType c [.element, .text, .comment] && !(decide (c = p)) &&
    !(decide (a = some c)) &&
    match a with
    | none => true
    | some x => match st p with
      | some r => decide (x ∈ r.children)
      | none => false

/-! ## Abstract trees -/

/-- The abstract tree shown at a node of a store (sec-annex-d-elements-store): what a renderer
    holds, independently of its handles. -/
inductive ATree (V : Type) where
  | frag (children : List (ATree V))
  | elem (name : String) (attrs : List (String × V)) (children : List (ATree V))
  | text (s : String)
  | comment (d : String)

/-- The abstract tree shown at node `n`, unfolding at most `k` levels (a store may be cyclic,
    sec-annex-d-elements-store). -/
def Store.view (st : Store N V) : Nat → N → Option (ATree V)
  | 0, _ => none
  | k + 1, n =>
    match st n with
    | none => none
    | some r =>
      match r.kind with
      | .text s => some (.text s)
      | .comment d => some (.comment d)
      | .fragment => (r.children.mapM (st.view k)).map ATree.frag
      | .element name as => (r.children.mapM (st.view k)).map (ATree.elem name as)

end SvelteElements
