/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: the analyzed template with snippets, render
  sites, `svelte:head`, `slot` elements and `svelte:boundary` (sec-css-analysis-template), and
  AncestorElements, DescendantElements, PossibleElementSiblings and NestedSiblings on it, in both
  directions (sec-ancestorelements, sec-descendantelements, sec-possibleelementsiblings).

  The parameter `seen` of the algorithms is one function, `closure`: an algorithm walks the template
  up to a place where it would go on at a snippet (its body, or its render sites) and names that
  place (`Key`); `closure` then visits every place that it reaches, each once. The order of the
  results differs from that of the algorithms; they are sets of candidates, and every candidate is
  evaluated.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Command

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle
open Lean (ToJson FromJson)

/-- The nodes that may render something other than their own children (sec-css-analysis-template): a
    component (`svelte:component` and `svelte:self` too), a legacy `slot` element, a
    `svelte:boundary`, a render tag, an `{@html ...}` tag. -/
inductive WKind where
  | comp | slot | boundary | render | html
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- What a render tag calls, or what one attribute of a component refers to, for the render sites
    (sec-css-analysis-template): a snippet declared in the component; an identifier that is not bound,
    an import or a prop; or anything else (a spread attribute and a `bind:` directive too). -/
inductive Callee where
  | snip (id : Nat)
  | ext
  | unknown
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A node of the template (sec-css-analysis-template): a regular element; a `svelte:element`; an if,
    await or key block (`none` for an absent fragment); an each block with its body and its `{:else}`
    fragment; a component, `slot` element, `svelte:boundary`, render tag or `{@html ...}` tag with its
    children and what it refers to; a snippet block with its name; `svelte:head`; text; the root
    fragment. The numbers identify elements and snippets, and name the other nodes for the choices of
    a concrete render. What an `{@html ...}` tag or another component renders is not part of a node:
    the analysis cannot see it. -/
inductive Node where
  | el (id : Nat) (tag : String) (attrs : List Attr) (kids : List Node)
  | dyn (id : Nat) (attrs : List Attr) (kids : List Node)
  | cond (id : Nat) (frags : List (Option (List Node)))
  | each (id : Nat) (body : List Node) (alt : Option (List Node))
  | wrap (id : Nat) (kind : WKind) (kids : List Node) (refs : List Callee)
  | snippet (id : Nat) (name : String) (kids : List Node)
  | head (kids : List Node)
  | text
  | root (kids : List Node)
deriving Repr, Inhabited, ToJson, FromJson

/-- The fragments of a node (sec-possibleelementsiblings). -/
def Node.frags : Node → List (Option (List Node))
  | .el _ _ _ k | .dyn _ _ k | .wrap _ _ k _ | .snippet _ _ k | .head k | .root k => [some k]
  | .cond _ fs => fs
  | .each _ b a => [some b, a]
  | .text => []

/-- The nodes of the fragment `i` of a node (sec-possibleelementsiblings). -/
def Node.frag (n : Node) (i : Nat) : List Node := ((n.frags[i]?).getD none).getD []

/-- The node is a regular element or a `svelte:element` (sec-css-analysis-template). -/
def Node.isElement : Node → Bool
  | .el .. | .dyn .. => true
  | _ => false

/-- The attributes of an element (sec-attributemightmatch). -/
def Node.attrs : Node → List Attr
  | .el _ _ a _ | .dyn _ a _ => a
  | _ => []

/-- The number of an element (0 for other nodes) (sec-css-scoped-elements). -/
def Node.id : Node → Nat
  | .el i _ _ _ | .dyn i _ _ => i
  | _ => 0

/-- The node is a snippet block with the number `s` (sec-css-analysis-template). -/
def Node.isSnip (s : Nat) : Node → Bool
  | .snippet i _ _ => i == s
  | _ => false

/-- One level of the path of a node: the node that owns the fragment, the index of the fragment and
    the index in it (sec-css-analysis-template). -/
structure Fr where
  owner : Node
  fi : Nat
  idx : Nat
deriving Repr, Inhabited

/-- A node of the template with its path, the innermost level first (sec-css-analysis-template). -/
structure At where
  node : Node
  ctx : List Fr
deriving Repr, Inhabited

/-- The number of the element (sec-css-scoped-elements). -/
def At.id (a : At) : Nat := a.node.id

/-- The regular element has the name `t`, ASCII case-insensitively (css.analysis.type). -/
def At.tagIs (e : At) (t : String) : Bool :=
  match e.node with
  | .el _ tag _ _ => ciEq tag t
  | _ => false

/-- The element is a `svelte:element` (css.analysis.type). -/
def At.isDyn (e : At) : Bool :=
  match e.node with
  | .dyn .. => true
  | _ => false

/-! ## All nodes -/

mutual

/-- The node with the path `c` and all nodes inside it, in document order
    (sec-css-analysis-template). -/
def nodeAll (c : List Fr) : Node → List At
  | n@(.el _ _ _ k) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@(.dyn _ _ k) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@(.cond _ fs) => ⟨n, c⟩ :: fragsAll n c 0 fs
  | n@(.each _ b a) => ⟨n, c⟩ :: (listAll n 0 c 0 b ++ optAll n c 1 a)
  | n@(.wrap _ _ k _) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@(.snippet _ _ k) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@(.head k) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@(.root k) => ⟨n, c⟩ :: listAll n 0 c 0 k
  | n@.text => [⟨n, c⟩]

/-- `nodeAll` for the fragments of a node, the first with the index `i` (sec-css-analysis-template). -/
def fragsAll (n : Node) (c : List Fr) (i : Nat) : List (Option (List Node)) → List At
  | [] => []
  | f :: fs => optAll n c i f ++ fragsAll n c (i + 1) fs

/-- `nodeAll` for a fragment that may be absent (sec-css-analysis-template). -/
def optAll (n : Node) (c : List Fr) (i : Nat) : Option (List Node) → List At
  | none => []
  | some f => listAll n i c 0 f

/-- `nodeAll` for the nodes of a fragment from the index `j` (sec-css-analysis-template). -/
def listAll (o : Node) (fi : Nat) (c : List Fr) (j : Nat) : List Node → List At
  | [] => []
  | m :: ms => nodeAll (⟨o, fi, j⟩ :: c) m ++ listAll o fi c (j + 1) ms

end

/-- All nodes of a template with their paths (sec-css-analysis-template). -/
def allNodes (t : List Node) : List At := nodeAll [] (.root t)

/-- The elements that the analysis receives (sec-css-analysis-template, the parameter `elements` of
    sec-prunestylesheet). -/
def elements (t : List Node) : List At := (allNodes t).filter (·.node.isElement)

/-- The path contains a `svelte:head` (step 2.a.iv of sec-prunestylesheet). -/
def inHead (c : List Fr) : Bool := c.any fun f => match f.owner with | .head _ => true | _ => false

/-- The elements that PruneStyleSheet compares with a selector: those that are not inside
    `svelte:head` (step 2.a.iv of sec-prunestylesheet, css.analysis.svelte-head). -/
def subjects (t : List Node) : List At := (elements t).filter fun e => !inHead e.ctx

/-! ## Render sites -/

/-- The numbers of the snippets declared in the component (sec-css-analysis-template). -/
def snippetIds (t : List Node) : List Nat :=
  (allNodes t).filterMap fun a => match a.node with | .snippet i _ _ => some i | _ => none

/-- The snippet blocks with the number `s` (one, if the numbers are different)
    (sec-css-analysis-template). -/
def decls (t : List Node) (s : Nat) : List At := (allNodes t).filter (·.node.isSnip s)

/-- The snippets that the references name (sec-css-analysis-template). -/
def named (refs : List Callee) : List Nat :=
  refs.filterMap fun | .snip i => some i | _ => none

/-- The snippets declared directly in a fragment whose names satisfy `p` (sec-css-analysis-template). -/
def direct (p : String → Bool) (kids : List Node) : List Nat :=
  kids.filterMap fun | .snippet i nm _ => if p nm then some i else none | _ => none

/-- The snippets of the component that a node may render (sec-css-analysis-template, the three rules
    for render sites): for a render tag, the one that its callee is bound to, none for an identifier
    that is not bound, an import or a prop, and every snippet otherwise; for a component, every snippet
    if it is unresolved, and otherwise those that its attributes name and those declared directly in
    its children; for a `svelte:boundary`, the `failed` and `pending` snippets declared directly in it
    and those that its attributes name. -/
def mayRender (t : List Node) : Node → List Nat
  | .wrap _ .render _ refs => if refs.contains .unknown then snippetIds t else named refs
  | .wrap _ .comp kids refs => if refs.contains .unknown then snippetIds t else named refs ++ direct (fun _ => true) kids
  | .wrap _ .boundary kids refs => named refs ++ direct (fun n => n == "failed" || n == "pending") kids
  | _ => []

/-- The render sites of the snippet `s` (sec-css-analysis-template). -/
def sites (t : List Node) (s : Nat) : List At := (allNodes t).filter fun a => (mayRender t a.node).contains s

/-! ## Visiting snippets once -/

/-- A place where an algorithm goes on at a snippet: `body`, the nodes inside the snippet (step 2.b of
    sec-descendantelements, NestedSiblings of a render tag or a component); `outer`, its render sites
    (step 2.a.i of sec-ancestorelements, step 2.d of sec-possibleelementsiblings). -/
inductive Key where
  | body (s : Nat)
  | outer (s : Nat)
deriving Repr, DecidableEq, Inhabited

/-- What an algorithm finds: an element, a node with unknown content (a component, a `slot` element, a
    render tag or an `{@html ...}` tag: sec-possibleelementsiblings), or a snippet at which it goes on. -/
inductive Hit where
  | el (e : At)
  | unk
  | go (k : Key)
deriving Inhabited

/-- The snippets at which the algorithm goes on (the parameter `seen`, sec-ancestorelements). -/
def gos (l : List Hit) : List Key := l.filterMap fun | .go k => some k | _ => none

/-- The elements (`some`) and the nodes with unknown content (`none`) among the hits
    (sec-possibleelementsiblings). -/
def outs (l : List Hit) : List (Option At) := l.filterMap fun | .el e => some (some e) | .unk => some none | .go _ => none

/-- How many places of `ids` are not in `seen` (the recursion of `closure` ends)
    (sec-ancestorelements). -/
def unseen (ids seen : List Key) : Nat := (ids.filter fun k => !seen.contains k).length

theorem unseen_lt {ids seen : List Key} {k : Key} (h1 : seen.contains k = false) (h2 : ids.contains k = true) :
    unseen ids (k :: seen) < unseen ids seen := by
  unfold unseen
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have hle : ∀ l : List Key, l.countP (fun x => !(k :: seen).contains x) ≤ l.countP (fun x => !seen.contains x) := by
    intro l
    refine List.countP_mono_left fun x _ h => ?_
    simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (List.contains_iff_mem.mp h2)
  have := hle l1
  have := hle l2
  simp only [List.countP_append, List.countP_cons, h1, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false] at *
  omega

/-- The results of the places `todo` and of every place that they reach, each place visited once: the
    parameter `seen` of AncestorElements, DescendantElements, PossibleElementSiblings and NestedSiblings
    (sec-ancestorelements, sec-descendantelements, sec-possibleelementsiblings). `step` gives what the
    algorithm finds at a place; `ids` are the places of the component. -/
def closure (ids : List Key) (step : Key → List Hit) (todo seen : List Key) : List Hit :=
  match todo with
  | [] => []
  | k :: ks =>
    if _h1 : seen.contains k = true then closure ids step ks seen
    else if _h2 : ids.contains k = true then step k ++ closure ids step (gos (step k) ++ ks) (k :: seen)
    else closure ids step ks seen
termination_by (unseen ids seen, todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (unseen_lt (by simpa using _h1) _h2)
  · exact Prod.Lex.right _ (by simp)

/-- All places of the component (sec-css-analysis-template). -/
def keys (t : List Node) : List Key := (snippetIds t).flatMap fun s => [.body s, .outer s]

/-- The hits `l`, and those of every snippet that they lead to (sec-ancestorelements). -/
def follow (t : List Node) (step : Key → List Hit) (l : List Hit) : List (Option At) :=
  outs (l ++ closure (keys t) step (gos l) [])

/-! ## AncestorElements -/

/-- Step 2 of AncestorElements (sec-ancestorelements) on a path, up to the first snippet block: the
    element ancestors, or only the first one if `adj`. Blocks, components and the other nodes are
    looked through (css.analysis.descendant). The clones of `selectedcontent` are left out
    (sec-annex-d-style-simplifications). -/
def up (adj : Bool) : List Fr → List Hit
  | [] => []
  | f :: rest =>
    match f.owner with
    | .snippet s _ _ => [.go (.outer s)]
    | .el .. | .dyn .. => .el ⟨f.owner, rest⟩ :: (if adj then [] else up adj rest)
    | _ => up adj rest

/-- Step 2.a.i of AncestorElements: what is found from the render sites of a snippet
    (sec-ancestorelements). -/
def upStep (t : List Node) (adj : Bool) : Key → List Hit
  | .outer s => (sites t s).flatMap fun a => up adj a.ctx
  | .body _ => []

/-- AncestorElements(node, adjacentOnly, seen) for a node with the path `c`
    (sec-ancestorelements, css.analysis.descendant). -/
def ancestorElements (t : List Node) (c : List Fr) (adj : Bool) : List At :=
  (follow t (upStep t adj) (up adj c)).filterMap id

/-- The element ancestors on the path itself, the nearest first; the first is the element parent
    (sec-css-analysis-template). -/
def pathElements : List Fr → List At
  | [] => []
  | f :: rest => if f.owner.isElement then ⟨f.owner, rest⟩ :: pathElements rest else pathElements rest

/-! ## DescendantElements -/

mutual

/-- Step 2 of DescendantElements (sec-descendantelements) for one node, up to the snippets that render
    tags may render. -/
def down (t : List Node) (adj : Bool) (c : List Fr) : Node → List Hit
  | n@(.el _ _ _ k) => .el ⟨n, c⟩ :: (if adj then [] else downList t adj n 0 c 0 k)
  | n@(.dyn _ _ k) => .el ⟨n, c⟩ :: (if adj then [] else downList t adj n 0 c 0 k)
  | n@(.cond _ fs) => downFrags t adj n c 0 fs
  | n@(.each _ b a) => downList t adj n 0 c 0 b ++ downOpt t adj n c 1 a
  | n@(.wrap _ kind k _) => downList t adj n 0 c 0 k ++
      (if kind == .render then (mayRender t n).map fun s => .go (.body s) else [])
  | n@(.snippet _ _ k) => downList t adj n 0 c 0 k
  | n@(.head k) => downList t adj n 0 c 0 k
  | n@(.root k) => downList t adj n 0 c 0 k
  | .text => []

/-- `down` for the fragments of a node (sec-descendantelements). -/
def downFrags (t : List Node) (adj : Bool) (n : Node) (c : List Fr) (i : Nat) : List (Option (List Node)) → List Hit
  | [] => []
  | f :: fs => downOpt t adj n c i f ++ downFrags t adj n c (i + 1) fs

/-- `down` for a fragment that may be absent (sec-descendantelements). -/
def downOpt (t : List Node) (adj : Bool) (n : Node) (c : List Fr) (i : Nat) : Option (List Node) → List Hit
  | none => []
  | some f => downList t adj n i c 0 f

/-- `down` for the nodes of a fragment from the index `j` (sec-descendantelements). -/
def downList (t : List Node) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (j : Nat) : List Node → List Hit
  | [] => []
  | m :: ms => down t adj (⟨o, fi, j⟩ :: c) m ++ downList t adj o fi c (j + 1) ms

end

/-- Step 2.b of DescendantElements: what is found in the body of a snippet (sec-descendantelements). -/
def downStep (t : List Node) (adj : Bool) : Key → List Hit
  | .body s => (decls t s).flatMap fun a => downList t adj a.node 0 a.ctx 0 (a.node.frag 0)
  | .outer _ => []

/-- DescendantElements(node, adjacentOnly, seen) of an element (sec-descendantelements). -/
def descendantElements (t : List Node) (e : At) (adj : Bool) : List At :=
  (follow t (downStep t adj) (downList t adj e.node 0 e.ctx 0 (e.node.frag 0))).filterMap id

/-! ## NestedSiblings and PossibleElementSiblings -/

/-- The element has a `slot` attribute and is a child of a component, which passes it to one of its
    slots (step 2.a.i of PossibleElementSiblings, step 4.b of NestedSiblings,
    sec-possibleelementsiblings). -/
def passed (o : Node) (as : List Attr) : Bool :=
  hasSlotAttr as && match o with | .wrap _ .comp _ _ => true | _ => false

/-- `passed` for the node that owns the innermost level of a path (sec-possibleelementsiblings). -/
def passedAt (c : List Fr) (as : List Attr) : Bool :=
  match c with
  | f :: _ => passed f.owner as
  | [] => false

mutual

/-- The scan of step 4.b of NestedSiblings with adjacentOnly ends at this node: it has a
    ~definitely~ entry (sec-possibleelementsiblings). An element always does, unless it is passed to a
    slot; a block does when none of its fragments is absent and each has such an entry; a
    `svelte:element`, a component, a `slot` element, a `svelte:boundary`, a render tag and an
    `{@html ...}` tag never do. -/
def ends (c : List Fr) : Node → Bool
  | .el _ _ as _ => !passedAt c as
  | n@(.cond _ fs) => !fs.isEmpty && endsFrags n c 0 fs
  | n@(.each _ b a) => endsList n 0 c 0 b && endsOpt n c 1 a
  | _ => false

/-- `ends` for every fragment of a block (steps 4.a and 4.c of NestedSiblings)
    (sec-possibleelementsiblings). -/
def endsFrags (n : Node) (c : List Fr) (i : Nat) : List (Option (List Node)) → Bool
  | [] => true
  | f :: fs => endsOpt n c i f && endsFrags n c (i + 1) fs

/-- `ends` for a fragment that may be absent (step 4.a of NestedSiblings)
    (sec-possibleelementsiblings). -/
def endsOpt (n : Node) (c : List Fr) (i : Nat) : Option (List Node) → Bool
  | none => false
  | some f => endsList n i c 0 f

/-- `ends` for some node of a fragment from the index `j` (step 4.c of NestedSiblings)
    (sec-possibleelementsiblings). -/
def endsList (o : Node) (fi : Nat) (c : List Fr) (j : Nat) : List Node → Bool
  | [] => false
  | m :: ms => ends (⟨o, fi, j⟩ :: c) m || endsList o fi c (j + 1) ms

end

mutual

/-- Step 4.b of NestedSiblings for one node (sec-possibleelementsiblings), up to the snippets that it
    may render: an element is found; a block gives what its fragments give; a component, a `slot`
    element, a render tag and an `{@html ...}` tag are found as nodes with unknown content, and these
    and a `svelte:boundary` give what their children and the bodies of their snippets give. Whether an
    entry is ~definitely~ or ~probably~ there matters only for where a scan ends, which is `ends`. -/
def scan (t : List Node) (d : Dir) (adj : Bool) (c : List Fr) : Node → List Hit
  | n@(.el ..) => [.el ⟨n, c⟩]
  | n@(.dyn ..) => [.el ⟨n, c⟩]
  | n@(.cond _ fs) => scanFrags t d adj n c 0 fs
  | n@(.each _ b a) => scanList t d adj n 0 c 0 b ++ scanOpt t d adj n c 1 a
  | n@(.wrap _ kind k _) => (if kind == .boundary then [] else [.unk]) ++ scanList t d adj n 0 c 0 k ++
      (mayRender t n).map fun s => .go (.body s)
  | _ => []

/-- `scan` for the fragments of a block (step 4 of NestedSiblings)
    (sec-possibleelementsiblings). -/
def scanFrags (t : List Node) (d : Dir) (adj : Bool) (n : Node) (c : List Fr) (i : Nat) : List (Option (List Node)) → List Hit
  | [] => []
  | f :: fs => scanOpt t d adj n c i f ++ scanFrags t d adj n c (i + 1) fs

/-- `scan` for a fragment that may be absent (step 4.a of NestedSiblings)
    (sec-possibleelementsiblings). -/
def scanOpt (t : List Node) (d : Dir) (adj : Bool) (n : Node) (c : List Fr) (i : Nat) : Option (List Node) → List Hit
  | none => []
  | some f => scanList t d adj n i c 0 f

/-- `scan` for the nodes of a fragment from the index `j`: from the first (~forward~) or from the last
    (~backward~), and with adjacentOnly up to the first node at which it ends (step 4.b of
    NestedSiblings)
    (sec-possibleelementsiblings). -/
def scanList (t : List Node) (d : Dir) (adj : Bool) (o : Node) (fi : Nat) (c : List Fr) (j : Nat) : List Node → List Hit
  | [] => []
  | m :: ms =>
    (if d = .bwd ∧ adj = true ∧ endsList o fi c (j + 1) ms = true then [] else scan t d adj (⟨o, fi, j⟩ :: c) m) ++
    (if d = .fwd ∧ adj = true ∧ ends (⟨o, fi, j⟩ :: c) m = true then [] else scanList t d adj o fi c (j + 1) ms)

end

/-- Step 2.a.i of PossibleElementSiblings: an element that is passed to a slot is not looked at among
    the nodes beside the start (sec-possibleelementsiblings). -/
def hide (o : Node) : Node → Node
  | n@(.el _ _ as _) => if passed o as then .text else n
  | n => n

/-- The nodes beside the node at a level, in the direction of the search, in document order, and the
    index of the first (step 2.a of PossibleElementSiblings, sec-possibleelementsiblings). -/
def beside (d : Dir) (f : Fr) : Nat × List Node :=
  match d with
  | .fwd => (f.idx + 1, ((f.owner.frag f.fi).drop (f.idx + 1)).map (hide f.owner))
  | .bwd => (0, ((f.owner.frag f.fi).take f.idx).map (hide f.owner))

/-- Step 2 of PossibleElementSiblings (sec-possibleelementsiblings) from a node with the path `c`, up to
    the first snippet block: the nodes beside it; if the search does not end there, and the node that
    owns the fragment is a block, a component, a `slot` element or a `svelte:boundary`, also those beside
    that node, and NestedSiblings of an each block for a node of its body (step 2.f); from a snippet
    block it goes on at the render sites. -/
def around (t : List Node) (d : Dir) (adj : Bool) : List Fr → List Hit
  | [] => []
  | f :: rest =>
    scanList t d adj f.owner f.fi rest (beside d f).1 (beside d f).2 ++
    (if adj && endsList f.owner f.fi rest (beside d f).1 (beside d f).2 then []
     else match f.owner with
      | .cond .. | .wrap .. => around t d adj rest
      | .each .. => (if f.fi = 0 then scan t d adj rest f.owner else []) ++ around t d adj rest
      | .snippet s _ _ => [.go (.outer s)]
      | _ => [])

/-- What the search for siblings finds at a snippet: in its body, or around its render sites
    (sec-possibleelementsiblings). -/
def sibStep (t : List Node) (d : Dir) (adj : Bool) : Key → List Hit
  | .body s => (decls t s).flatMap fun a => scanList t d adj a.node 0 a.ctx 0 (a.node.frag 0)
  | .outer s => (sites t s).flatMap fun a => around t d adj a.ctx

/-- PossibleElementSiblings(node, direction, adjacentOnly) for a node with the path `c`: the elements,
    and `none` for the nodes with unknown content (sec-possibleelementsiblings, css.analysis.sibling). -/
def possibleSiblings (t : List Node) (d : Dir) (adj : Bool) (c : List Fr) : List (Option At) :=
  follow t (sibStep t d adj) (around t d adj c)

end SvelteStyle.Pkg17Styling06
