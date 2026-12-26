/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: AppendStyles (sec-css-output-injected-client) on a DOM with
  several documents, shadow trees and trees that are in neither.

  The DOM is a list of nodes with parent pointers. The root of a node, the head of a document, the target of a style
  element and the style elements that it has are computed from this DOM; a style element is a node with the effective style
  sheet of a component as its text. Instances are created by `mount()` (also by blocks: an operation may mount
  into an element of another instance), take over the nodes of a server-rendered page, are destroyed, and run their first
  effects at the next flush, while the application moves elements between the trees.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle

/-- What a node is (sec-normative-references-dom): a Document, the `head` element of a document, a DocumentFragment, a ShadowRoot with
    its host, an element (with its attributes, and the element instance that it is, if it is one), the place at which an
    instance is inserted (a text or comment node), and a `style` element that holds the style sheet of a component. -/
inductive Kind where
  | doc
  | head
  | frag
  | shadow (host : Nat)
  | el (tag : String) (attrs : List (String × String)) (src : Option (Nat × Nat))
  | anchor
  | style (x : Content)
deriving Inhabited

/-- A node (sec-normative-references-dom): its parent, its node document, and the mount whose instances created it or took it
    over. Nodes are identified by their place in the list; children are in the order of the list. -/
structure DN where
  kind : Kind
  parent : Option Nat := none
  doc : Nat := 0
  owner : Option Nat := none
deriving Inhabited

/-- A first effect that has not run (step 1 of AppendStyles, sec-css-output-injected-client): the mount, the node at which the
    instance is inserted, and the component. -/
structure Pend where
  mount : Nat
  anchor : Nat
  comp : Nat
deriving Inhabited

/-- The state: the nodes, the first effects that have not run, and the number of mounts so far. -/
structure St where
  nodes : List DN := []
  pend : List Pend := []
  mounts : Nat := 0
deriving Inhabited

/-! ## Roots and targets -/

/-- Goes from a node to its parent at most `n` times (sec-normative-references-dom). -/
def climb (ns : List DN) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i => match ns[i]? with
    | none => i
    | some d => match d.parent with
      | none => i
      | some p => climb ns n p

/-- The root of a node: the last of its ancestors (DOM, "root"); that it is this one is `rootOf_eq`. -/
def rootOf (ns : List DN) (i : Nat) : Nat := climb ns ns.length i

/-- The node is the `head` element of the document `d`. -/
def isHeadOf (d : Nat) (x : DN) : Bool :=
  match x.kind with
  | .head => x.parent == some d
  | _ => false

/-- The head element of a document, if it has one (`document.head` in the HTML Standard). -/
def headOf (ns : List DN) (d : Nat) : Option Nat := ns.findIdx? (isHeadOf d)

/-- Steps 1 to 4 of AppendStyles (sec-css-output-injected-client): the target for an instance inserted at the node `a`: the root of `a` if
    it is a ShadowRoot, the head of the root if it is a Document, and the head of the node document of the root otherwise. -/
def targetOf (ns : List DN) (a : Nat) : Option Nat :=
  match ns[rootOf ns a]? with
  | none => none
  | some d => match d.kind with
    | .shadow _ => some (rootOf ns a)
    | .doc => headOf ns (rootOf ns a)
    | _ => headOf ns d.doc

/-- The style sheet that a node adds to the node `u`: that of a style element which is a child of `u`. -/
def styleIn (u : Nat) (d : DN) : Option Content :=
  match d.kind with
  | .style x => if d.parent = some u then some x else none
  | _ => none

/-- The style sheets of the style elements that are children of `u`, in their order (sec-css-output). -/
def stylesIn (ns : List DN) (u : Nat) : List Content := ns.filterMap (styleIn u)

/-- The node document of a node. -/
def docOf (ns : List DN) (i : Nat) : Nat := (ns[i]?.map (·.doc)).getD 0

/-- **AppendStyles** (sec-css-output-injected-client) for an instance of the component number `c` inserted at `a`: step 5 appends a style
    element with the effective style sheet of the component to the target unless it has one. The implementation
    identifies a style element by its text here, which contains the scope class name; how it does is
    implementation-defined (Annex E). Without a `head` nothing is added (Annex E). -/
def appendTo (cs : List Compiled) (ns : List DN) (a c : Nat) : List DN :=
  match targetOf ns a, cs[c]? with
  | some u, some k =>
    if k.content ∈ stylesIn ns u then ns else ns ++ [{ kind := .style k.content, parent := some u, doc := docOf ns u }]
  | _, _ => ns

/-! ## Instances -/

/-- What an instance creates (sec-instantiatecomponent): an element of the template (the number `elem`) of the component whose instance it is
    in, with its attributes, an instance of another component with what that creates, or the content of a snippet of the component
    `comp`, such as the children that it passes: elements of `comp`, wherever the snippet is rendered. -/
inductive Out where
  | el (tag : String) (attrs : List (String × String)) (elem : Nat) (kids : List Out)
  | inst (comp : Nat) (body : List Out)
  | snip (comp : Nat) (body : List Out)
deriving Inhabited, Lean.FromJson

/-- Whether instances of the component number `c` run AppendStyles (sec-css-output): not with `css: "external"`. -/
def injects (cs : List Compiled) (c : Nat) : Bool := (cs[c]?.map Compiled.injects).getD false

mutual

/-- The components of the instances in the output, in the order of their creation. -/
def instsO : Out → List Nat
  | .el _ _ _ kids => instsL kids
  | .inst c body => c :: instsL body
  | .snip _ body => instsL body

/-- The components of the instances in a list of outputs. -/
def instsL : List Out → List Nat
  | [] => []
  | x :: xs => instsO x ++ instsL xs

end

mutual

/-- Creates the nodes of an output as children of `p`, for an instance of the component number `c` of the mount `m` (none: the nodes of a
    server-rendered page, for which no effect is created): each instance has a first effect with the node at which it
    is inserted if its component has an injected style sheet (step 1 of AppendStyles). -/
def put (cs : List Compiled) (m : Option Nat) (c p : Nat) : Out → List DN × List Pend → List DN × List Pend
  | .el tag attrs e kids, x =>
    putL cs m c x.1.length kids (x.1 ++ [{ kind := .el tag attrs (some (c, e)), parent := some p, doc := docOf x.1 p, owner := m }], x.2)
  | .inst c' body, x =>
    putL cs m c' p body (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := m }],
      match m with
      | none => x.2
      | some m => if injects cs c' then x.2 ++ [⟨m, x.1.length, c'⟩] else x.2)
  | .snip c' body, x => putL cs m c' p body x

/-- `put` for a list of outputs. -/
def putL (cs : List Compiled) (m : Option Nat) (c p : Nat) : List Out → List DN × List Pend → List DN × List Pend
  | [], x => x
  | y :: ys, x => putL cs m c p ys (put cs m c p y x)

end

/-! ## Operations -/

/-- What happens on a page (sec-css-output-injected-client): an instance of the component `c` that creates `body` is mounted into the node
    `t`, by `mount()` or by a block of another instance; a server-rendered page is hydrated at `t` with such an instance; the
    `m`-th mount is destroyed; the application moves an element to another parent or removes it; the effects run. -/
inductive Op where
  | mount (t c : Nat) (body : List Out)
  | hydrate (t c : Nat) (body : List Out)
  | destroy (m : Nat)
  | move (i p : Nat)
  | remove (i : Nat)
  | flush
deriving Inhabited, Lean.FromJson

/-- Elements and the places of instances. The application moves and removes only these: not the `head` of a document and
    not a style element that a component added. -/
def movable (d : DN) : Bool :=
  match d.kind with
  | .el .. | .anchor => true
  | _ => false

/-- The node `i` is `a` or in the tree below it, shadow trees included (DOM, "shadow-including inclusive descendant"). -/
def under (ns : List DN) (a : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => i == a || match ns[i]? with
    | none => false
    | some d => match d.kind, d.parent with
      | .shadow h, _ => under ns a n h
      | _, some p => under ns a n p
      | _, none => false

/-- Changes the parent of the nodes for which `f` is true. -/
def reparent (f : Nat → DN → Bool) (p : Option Nat) (ns : List DN) : List DN :=
  ns.mapIdx fun i d => if f i d then { d with parent := p } else d

/-- Adoption (DOM, "adopt"): the nodes for which `f` is true get the node document `d'`. -/
def adopt (f : Nat → DN → Bool) (d' : Nat) (ns : List DN) : List DN :=
  ns.mapIdx fun i d => if f i d then { d with doc := d' } else d

/-- The instances of the mount `m` take over nodes of the server-rendered page. -/
def claim (f : Nat → DN → Bool) (m : Nat) (ns : List DN) : List DN :=
  ns.mapIdx fun i d => if f i d then { d with owner := some m } else d

/-- The node is an outermost node of the mount `m`: its parent does not belong to the mount. -/
def topOf (ns : List DN) (m : Nat) (d : DN) : Bool :=
  d.owner == some m && !(d.parent.any fun p => ns[p]?.any fun e => e.owner == some m)

/-- One operation (sec-css-output-injected-client). `destroy` removes the outermost nodes of the mount, with what is in them, and destroys its
    effects, also those that have not run; an instance that hydrates takes the target as the node at which it is inserted, since
    its nodes are in the tree of the target. -/
def step (cs : List Compiled) (s : St) : Op → St
  | .mount t c body =>
    let x := put cs (some s.mounts) c t (.inst c body) (s.nodes, s.pend)
    ⟨x.1, x.2, s.mounts + 1⟩
  | .hydrate t c body =>
    ⟨claim (fun i d => d.owner.isNone && movable d && under s.nodes t (s.nodes.length + 1) i && i != t) s.mounts s.nodes,
      s.pend ++ ((c :: instsL body).filter (injects cs)).map (fun c' => ⟨s.mounts, t, c'⟩), s.mounts + 1⟩
  | .destroy m =>
    { s with nodes := reparent (fun _ d => topOf s.nodes m d) none s.nodes, pend := s.pend.filter fun q => q.mount != m }
  | .move i p =>
    if under s.nodes i (s.nodes.length + 1) p then s
    else { s with nodes := adopt (fun j _ => under s.nodes i (s.nodes.length + 1) j) (docOf s.nodes p) (reparent (fun j d => j == i && movable d) (some p) s.nodes) }
  | .remove i => { s with nodes := reparent (fun j d => j == i && movable d) none s.nodes }
  | .flush => { s with nodes := s.pend.foldl (fun ns q => appendTo cs ns q.anchor q.comp) s.nodes, pend := [] }

/-- A sequence of operations. -/
def run (cs : List Compiled) (s : St) (ops : List Op) : St := ops.foldl (step cs) s

/-! ## Server-rendered pages -/

/-- The parsed `head` of server rendering (sec-css-output-injected-server): a `style` element for each style sheet, another element for the
    rest of the content. -/
def headNodes (cs : List Compiled) (h d : Nat) (l : List (String ⊕ Nat)) : List DN :=
  l.filterMap fun
    | .inl s => some { kind := .el s [] none, parent := some h, doc := d }
    | .inr c => cs[c]?.map fun k => { kind := .style k.content, parent := some h, doc := d }

/-- The components of a page as `serverHead` (FullRuntime.lean) reads them. -/
def rendered (cs : List Compiled) (l : List Nat) : List ServerComp :=
  l.filterMap fun c => cs[c]?.map fun k => ⟨c, k.injected, k.customElement⟩

/-- A server-rendered page in the document `d` with the head `h`: the output of the component `c` in the target `t`, and in the head the `head` of server rendering
    (`serverHead`), whose other content is `content` (sec-css-output-injected-server). -/
def serve (cs : List Compiled) (s : St) (d h t c : Nat) (body : List Out) (content : List String) : St :=
  let x := put cs none c t (.inst c body) (s.nodes, s.pend)
  { s with nodes := x.1 ++ headNodes cs h d (serverHead content (rendered cs (c :: instsL body))) }

/-! ## The rules that apply -/

/-- The style sheets that apply to the tree with the root `r` (sec-css-output, CSS Scoping): those of the style elements of a shadow root,
    or of the head of a document, with the CSS `ext r` that the application adds to the tree (the CSS that the
    compiler returned, sec-css-output-external). -/
def sheetsOf (ns : List DN) (ext : Nat → List Content) (r : Nat) : List Content :=
  match ns[r]? with
  | none => []
  | some d => match d.kind with
    | .shadow _ => ext r ++ stylesIn ns r
    | .doc => ext r ++ ((headOf ns r).map (stylesIn ns)).getD []
    | _ => []

/-- The children of a node that are elements. -/
def childrenOf (ns : List DN) (i : Nat) : List Nat :=
  (List.range ns.length).filter fun j => ns[j]?.any fun d => d.parent == some i && match d.kind with
    | .el .. => true
    | _ => false

/-- The information of a node for selector matching. -/
def infoOf (ns : List DN) (i : Nat) : Info Own :=
  match ns[i]? with
  | some ⟨.el tag attrs src, _, _, _⟩ => { tag, attrs, src := src.map fun (c, e) => ⟨i, c, e⟩ }
  | _ => { tag := "", attrs := [] }

/-- The tree below a node, down to the depth `n`. -/
def treeOf (ns : List DN) : Nat → Nat → Tree Own
  | 0, i => .mk (infoOf ns i) []
  | n + 1, i => .mk (infoOf ns i) ((childrenOf ns i).map (treeOf ns n))

/-- The rule `R` of the style sheet `x` applies to the element at `p` of the page as `x` sees it (`view`) (sec-scoped-styles). -/
def applies (o : Opq Own) (R : FlatRule) (p : Pos Own) : Bool := R.sel.any fun c => matchCx o c p

/-- The properties that the style sheets `xs` give the element instance `w` of the page `t` (sec-scoped-styles). -/
def propsFor (cs : List Compiled) (o : Opq Own) (xs : List Content) (t : Tree Own) (w : Own) : List String :=
  xs.flatMap fun x => ((treePos [] (view cs x.scope t)).filter fun p => p.info.src == some w).flatMap fun p =>
    (x.rules.filter fun R => applies o R p).flatMap (·.props)

end SvelteStyle.Pkg17Styling10
