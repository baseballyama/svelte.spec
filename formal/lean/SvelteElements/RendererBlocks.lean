/-
  Annex D.12 (SvelteElements): updates that create, move and remove nodes, and the destruction
  of block content, as renderer programs derived from the client model
  (sec-annex-d-elements-rblocks).

  `RendererMount.lean` derives the update program only for updates that keep every node
  (`sameL`). This file derives it for every update of the client model `SvelteRender`, from the
  instances before and after it: a branch switch of `#if` or `#await`, a new element of
  `svelte:element`, a changed key of `#key`, items of `#each` that are added, moved or removed, its
  fallback, and a boundary that changes its content. The program follows the identities of the
  client model's DOM nodes (`NodeId`):

  * the templates carry the identities (`INode`, `iOfInstL`; `stripL_iOfInstL` relates them to the
    templates `tOfInstL` of `RendererInt.lean`);
  * the store nodes of a template are recorded in a laid-out template (`PN`, a template with the
    position of each node) and `LaysP` says that the store shows it, parents included;
  * `updL p avail news` updates the children of `p`: a new node whose identity and kind are those
    of an old child of `p` that is still available keeps that store node (`pick`), which is
    patched (`setText`, `attrPatch`), updated recursively and moved to the end of `p`
    (`insert(p, x, null)`); any other new node is mounted (`mountNode`); the old children that no
    new node kept are removed (`remove`), with no listener call: the destruction of block content
    during an update.

  Theorems (on the reference store, with an `ok` outcome for each listener):

  * `mountP_ref`, `mountPL_ref` (`RendererBlocksStore.lean`): the mount program lays its template
    out, parents included.
  * `patchP_ref`, `updL_ref` (`RendererBlocksProofs.lean`): the update program lays the new
    template out, with the store nodes of the kept nodes, new nodes for the others, and every other
    node unchanged; every node of the new layout is either a node of the same identity in the old
    layout, at the same store node, or a store node created by the update.
  * `inv_mount`, `inv_upd`, `chain_ref`, `run_store`, `run_client_store`,
    `run_update_store_render` (`RendererBlocksRun.lean`): for every run of the client model (a
    mount, then any updates), the derived programs of the run leave the store showing, under the
    target, the client model's DOM of the last instances, which is `SvelteRender.render` in the
    last scope when no boundary of the instances before the last update has failed
    (`SvelteRender.reach_view`); `upd_new_nodes_new`: the client nodes that an update creates get
    store nodes that did not exist before.
  * `upd_keeps`, `run_update_keeps` (`RendererBlocksKeepStore.lean`, with the invariants of the
    client model of `RendererBlocksKeep*.lean`): along every run, a node of the new layout, at any
    depth, keeps the identity and store node of its old node exactly when the client model keeps
    it, and gets a store node that did not exist before exactly when the client model creates it.

  The values are the Strings of the client model (`EData.attrs`), the element of `svelte:element`
  has the client model's tag (`normTag`), `{@html}` is left out (`iOfInst` of `.raw` is empty),
  and the update program adds and removes no listener of a kept element.
-/
import SvelteElements.RendererMount
import SvelteRender.Fresh

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Templates with the identities of the client model -/

/-- A template node with the identity of the client model's DOM node it stands for
    (sec-custom-renderer-nodes, sec-annex-d-render-dom; sec-annex-d-elements-rblocks): a text, or
    an element with its name, attributes, event attributes and children. -/
inductive INode where
  | text (id : SvelteRender.NodeId) (s : String)
  | elem (id : SvelteRender.NodeId) (name : String) (attrs : List (String × String))
      (evs : List (String × Bool × Nat)) (cs : List INode)

section compile
variable {W : Type}

mutual
/-- `tOfInst` with identities (sec-custom-renderer-nodes, sec-annex-d-elements-rblocks). -/
def iOfInst : SvelteRender.Inst W → List INode
  | .text id s => [.text id s]
  | .raw _ _ _ => []
  | .elem id _ tag d cs => [.elem id tag d.attrs (lisOf d.listeners) (iOfInstL cs)]
  | .none => []
  | .ifb _ c => iOfInstL c
  | .each items _ fb => iOfInstL items ++ iOfInstL fb
  | .item _ c => iOfInstL c
  | .key _ c => iOfInstL c
  | .await _ c => iOfInstL c
  | .call _ c => iOfInstL c
  | .comp c => iOfInstL c
  | .dyn _ c => iOfInstL c
  | .boundary _ c => iOfInstL c

/-- `iOfInst` of each instance of a list, in order (sec-annex-d-elements-rblocks). -/
def iOfInstL : List (SvelteRender.Inst W) → List INode
  | [] => []
  | x :: xs => iOfInst x ++ iOfInstL xs
end

end compile

mutual
/-- The template node without its identity (sec-annex-d-elements-rblocks). -/
def strip : INode → TNode String
  | .text _ s => .text s
  | .elem _ n as evs cs => .elem n as evs (stripL cs)

/-- `strip` of each node (sec-annex-d-elements-rblocks). -/
def stripL : List INode → List (TNode String)
  | [] => []
  | t :: ts => strip t :: stripL ts
end

theorem stripL_append (a b : List INode) : stripL (a ++ b) = stripL a ++ stripL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [stripL, ih]

theorem tOfInstL_append {W : Type} (a b : List (SvelteRender.Inst W)) :
    tOfInstL (a ++ b) = tOfInstL a ++ tOfInstL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [tOfInstL, ih]

mutual
/-- The template with identities is the template of `RendererInt.lean` (sec-annex-d-elements-rblocks). -/
theorem strip_iOfInst {W : Type} : ∀ (x : SvelteRender.Inst W), stripL (iOfInst x) = tOfInst x
  | .text _ _ => rfl
  | .raw _ _ _ => rfl
  | .elem _ _ _ _ cs => by simp [iOfInst, tOfInst, stripL, strip, stripL_iOfInstL cs]
  | .none => rfl
  | .ifb _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .each items _ fb => by
    simp [iOfInst, tOfInst, stripL_append, stripL_iOfInstL items, stripL_iOfInstL fb]
  | .item _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .key _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .await _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .call _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .comp c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .dyn _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]
  | .boundary _ c => by simp [iOfInst, tOfInst, stripL_iOfInstL c]

/-- `strip_iOfInst` for lists (sec-annex-d-elements-rblocks). -/
theorem stripL_iOfInstL {W : Type} : ∀ (xs : List (SvelteRender.Inst W)),
    stripL (iOfInstL xs) = tOfInstL xs
  | [] => rfl
  | x :: xs => by simp [iOfInstL, tOfInstL, stripL_append, strip_iOfInst x, stripL_iOfInstL xs]
end

/-! ## Laid-out templates -/

/-- A template node laid out on the store (sec-annex-d-elements-rblocks): the node with its
    identity and the store node `x` that shows it. -/
inductive PN where
  | text (id : SvelteRender.NodeId) (x : Nat) (s : String)
  | elem (id : SvelteRender.NodeId) (x : Nat) (name : String) (attrs : List (String × String))
      (evs : List (String × Bool × Nat)) (cs : List PN)

/-- The store node of a laid-out node (sec-annex-d-elements-rblocks). -/
def PN.pos : PN → Nat
  | .text _ x _ => x
  | .elem _ x _ _ _ _ => x

/-- The identity of a laid-out node (sec-annex-d-elements-rblocks). -/
def PN.id : PN → SvelteRender.NodeId
  | .text id _ _ => id
  | .elem id _ _ _ _ _ => id

mutual
/-- The store nodes of a laid-out node and its descendants, in document order
    (sec-annex-d-elements-rblocks). -/
def posT : PN → List Nat
  | .text _ x _ => [x]
  | .elem _ x _ _ _ cs => x :: posL cs
/-- `posT` of each node (sec-annex-d-elements-rblocks). -/
def posL : List PN → List Nat
  | [] => []
  | t :: ts => posT t ++ posL ts
end

mutual
/-- The identity and store node of a laid-out node and of its descendants
    (sec-annex-d-elements-rblocks). -/
def idPosT : PN → List (SvelteRender.NodeId × Nat)
  | .text id x _ => [(id, x)]
  | .elem id x _ _ _ cs => (id, x) :: idPosL cs
/-- `idPosT` of each node (sec-annex-d-elements-rblocks). -/
def idPosL : List PN → List (SvelteRender.NodeId × Nat)
  | [] => []
  | t :: ts => idPosT t ++ idPosL ts
end

mutual
/-- The template node that a laid-out node shows (sec-annex-d-elements-rblocks). -/
def iOf : PN → INode
  | .text id _ s => .text id s
  | .elem id _ n as evs cs => .elem id n as evs (iOfL cs)
/-- `iOf` of each node (sec-annex-d-elements-rblocks). -/
def iOfL : List PN → List INode
  | [] => []
  | t :: ts => iOf t :: iOfL ts
end

mutual
/-- The layout that the mount program of a template node gives, from `len`: each node at the
    position that `mountNode` allocates for it (sec-annex-d-elements-rblocks). -/
def pnOf : INode → Nat → PN
  | .text id s, len => .text id len s
  | .elem id n as evs cs, len => .elem id len n as evs (pnOfL cs (len + 1))
/-- `pnOf` of each node of a list, each after the nodes of the previous ones
    (sec-annex-d-elements-rblocks). -/
def pnOfL : List INode → Nat → List PN
  | [], _ => []
  | t :: ts, len => pnOf t len :: pnOfL ts (len + sizeT (strip t))
end

mutual
/-- The store shows a laid-out node under the parent `par` (sec-renderer-objects,
    sec-custom-renderer-nodes; sec-annex-d-elements-rblocks): its store node has the text, or the
    element name, the value of each attribute name that the `setAttribute` calls of the template
    leave (`setAll`), as children the store nodes of its children, which it lays out, and `par` as
    its parent. -/
def LaysP (st : Store Nat String) (par : Nat) : PN → Prop
  | .text _ x s => ∃ r, st x = some r ∧ r.kind = .text s ∧ r.parent = some par
  | .elem _ x n as _ cs => ∃ r as0, st x = some r ∧ r.kind = .element n as0 ∧
      (∀ j, getAttr j as0 = getAttr j (setAll as)) ∧ r.children = cs.map PN.pos ∧
      r.parent = some par ∧ LaysPL st x cs
/-- `LaysP` for each node of a list, with the same parent (sec-annex-d-elements-rblocks). -/
def LaysPL (st : Store Nat String) (par : Nat) : List PN → Prop
  | [] => True
  | t :: ts => LaysP st par t ∧ LaysPL st par ts
end

/-! ## The update program -/

/-- Whether an old laid-out node can be kept for a new template node
    (sec-annex-d-elements-rblocks): the same identity of the client model, and the same kind (a
    text, or an element of the same name, renderer.tree.elements). -/
def compat : PN → INode → Bool
  | .text id _ _, .text id' _ => id == id'
  | .elem id _ n _ _ _, .elem id' n' _ _ _ => id == id' && n == n'
  | _, _ => false

/-- The first available old node that can be kept for `t`, and the others in order
    (sec-annex-d-elements-rblocks). -/
def pick (t : INode) : List PN → Option (PN × List PN)
  | [] => none
  | o :: os => if compat o t then some (o, os) else (pick t os).map (fun q => (q.1, o :: q.2))

/-- `remove` for each node, then the continuation (sec-renderer-objects `remove`,
    renderer.event.no-remove-on-destroy; sec-annex-d-elements-rblocks). -/
def removeAll {E : Type} : List Nat → XProg String E → XProg String E
  | [], k => k
  | x :: xs, k => .remove x (removeAll xs k)

variable {E : Type}

mutual
/-- The update of a kept node `o` to the template node `t` (markup.expression-tag.update,
    attr.runtime.update; sec-annex-d-elements-rblocks): `setText` on a text node; on an element,
    `attrPatch` and the update of its children. -/
def patchP (o : PN) (t : INode) (len : Nat) (k : Nat → XProg String E) : XProg String E :=
  match o, t with
  | .text _ x _, .text _ s => .setText x s (k len)
  | .elem _ x _ as _ cs, .elem _ _ as' _ cs' => attrPatch x as as' (updL x cs cs' len k)
  | _, _ => k len

/-- **The update of the children of `p`** (sec-custom-renderer-nodes, sec-renderer-objects,
    if.update.switch, key.change, each.keyed.insert, each.keyed.move, each.keyed.remove,
    svelte-element.tag-change; sec-annex-d-elements-rblocks): the old children of `p` that are
    still available are `avail`; for each new node in order, the first available old node that
    can be kept is patched and moved to the end of `p`, and a node that cannot be kept is mounted
    at the end of `p`; the old nodes that no new node kept are then removed. -/
def updL (p : Nat) (avail : List PN) (news : List INode) (len : Nat) (k : Nat → XProg String E) :
    XProg String E :=
  match news with
  | [] => removeAll (avail.map PN.pos) (k len)
  | t :: ts =>
    match pick t avail with
    | some (o, rest) => patchP o t len (fun len' => .insert p o.pos none (updL p rest ts len' k))
    | none => mountNode p (strip t) len (fun len' => updL p avail ts len' k)
end

mutual
/-- The layout after `patchP`, and the number of variables bound (sec-annex-d-elements-rblocks). -/
def resP (o : PN) (t : INode) (len : Nat) : PN × Nat :=
  match o, t with
  | .text _ x _, .text id s => (.text id x s, len)
  | .elem _ x _ _ _ cs, .elem id n as' evs cs' =>
    let r := resL cs cs' len
    (.elem id x n as' evs r.1, r.2)
  | _, _ => (o, len)

/-- The layout after `updL`, and the number of variables bound (sec-annex-d-elements-rblocks). -/
def resL (avail : List PN) (news : List INode) (len : Nat) : List PN × Nat :=
  match news with
  | [] => ([], len)
  | t :: ts =>
    match pick t avail with
    | some (o, rest) =>
      let a := resP o t len
      let b := resL rest ts a.2
      (a.1 :: b.1, b.2)
    | none =>
      let b := resL avail ts (len + sizeT (strip t))
      (pnOf t len :: b.1, b.2)
end

mutual
/-- The number of listeners that `patchP` adds: those of the nodes it mounts
    (renderer.event.listener; sec-annex-d-elements-rblocks). -/
def evP (o : PN) (t : INode) : Nat :=
  match o, t with
  | .elem _ _ _ _ _ cs, .elem _ _ _ _ cs' => evL cs cs'
  | _, _ => 0

/-- The number of listeners that `updL` adds (renderer.event.listener;
    sec-annex-d-elements-rblocks). -/
def evL (avail : List PN) (news : List INode) : Nat :=
  match news with
  | [] => 0
  | t :: ts =>
    match pick t avail with
    | some (o, rest) => evP o t + evL rest ts
    | none => evNT (strip t) + evL avail ts
end

end SvelteElements.Ext.Blk
