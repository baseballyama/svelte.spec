/-
  Annex D.12 (SvelteElements): hydration of DOM content that contains custom renderer components
  (sec-custom-renderer-hydration, renderer.server.hydrate; sec-annex-d-elements-rext).

  The server output of a tree of `SvelteElements.Full.SNode` (text, elements, components; a
  custom renderer component renders nothing, `Full.server_renders_nothing`) is written with the
  markers that the parent emits for any component (`srvL`): an opening and a closing comment,
  whose texts are parameters (sec-hydration-markers: implementation-defined). The client mounts
  the same tree (`cliL`): DOM content as nodes, and each custom renderer component as the node of
  its crossing (sec-crossrenderers step 6; in the DOM, an empty text node, renderer.cross.no-node),
  numbered in document order. Hydration (`hydL`) claims the server's nodes and creates, at the
  position of each custom renderer component, between its markers, the node of its crossing; the
  content of a custom renderer component is never hydrated (it has no server output). The root is
  found by its opening marker (`hydrateRoot`), and `unmountRoot` removes the nodes from the
  opening marker to the closing marker of the root.

  This is a list model without node identities: `hydN` writes the node of a crossing between the
  markers of its component, and `unmountRoot` drops the nodes of the root, both by definition,
  so the unmount conjuncts of `hydrate_custom_renderer` hold by construction, and the content of
  a crossing is not represented. What it proves is the claim: every server node is claimed, one
  crossing is created per custom renderer component, and the result without markers is the
  client's mount. The placement of the node and the unmount are derived from the calls of the
  implementation, with identities, in `RendererExtStore.lean` (`hydrate_cross_unmount`,
  `hydrate_root_unmount`, `teardown_removes_content`, `anchor_before_root_stays`).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.Full.Server

namespace SvelteElements.Ext.Hyd

open SvelteElements.Full

/-- A node of the host DOM (sec-custom-renderer-hydration): a text, an element with its children,
    a comment (a hydration marker), or the node of the crossing of the `i`-th custom renderer
    component (renderer.cross.node, renderer.cross.no-node). -/
inductive HNode where
  | text (s : String)
  | el (name : String) (children : List HNode)
  | comment (d : String)
  | crossing (i : Nat)

section
variable (op cl : String)

mutual
/-- The server output of a node with hydration markers (renderer.server.renders-nothing,
    sec-hydration-markers): a component, of a custom renderer or not, is between an opening and a
    closing marker; a custom renderer component has nothing between them. -/
def srvN : SNode → List HNode
  | .text s => [.text s]
  | .el n cs => [.el n (srvL cs)]
  | .comp true _ _ => [.comment op, .comment cl]
  | .comp false _ tpl => .comment op :: srvL tpl ++ [.comment cl]

/-- `srvN` of each node of a list (renderer.server.renders-nothing). -/
def srvL : List SNode → List HNode
  | [] => []
  | n :: ns => srvN n ++ srvL ns
end

mutual
/-- A client mount of a node, without markers (sec-mount, renderer.server.hydrate "as if it were
    mounted"): DOM content as nodes, each custom renderer component as the node of its crossing,
    numbered from `i` in document order. Returns the nodes and the next number. -/
def cliN : SNode → Nat → List HNode × Nat
  | .text s, i => ([.text s], i)
  | .el n cs, i => let r := cliL cs i; ([.el n r.1], r.2)
  | .comp true _ _, i => ([.crossing i], i + 1)
  | .comp false _ tpl, i => cliL tpl i

/-- `cliN` of each node of a list, in order (sec-mount). -/
def cliL : List SNode → Nat → List HNode × Nat
  | [], i => ([], i)
  | n :: ns, i => let a := cliN n i; let b := cliL ns a.2; (a.1 ++ b.1, b.2)
end

/-- What hydration does with a node (sec-hydration-repairs, renderer.server.hydrate): it claims a
    server node, or creates a node that the server did not render. -/
inductive HAct where
  | claim
  | create
deriving DecidableEq, Repr

mutual
/-- Hydrate one node from the server's nodes `xs`, with `i` the number of the next crossing
    (sec-hydrateroot, sec-hydration-repairs, renderer.server.hydrate): a text claims a text node
    and takes the client's text (hydrate.text.repair); an element claims an element and hydrates
    its children, all of them; a component claims its opening marker, hydrates its template (a
    custom renderer component: creates the node of its crossing there, "at its position, as if it
    were mounted") and claims its closing marker. Any other node is a mismatch (none). Returns the
    hydrated nodes, the next number, the server's nodes left and the log. -/
def hydN : SNode → Nat → List HNode → Option (List HNode × Nat × List HNode × List HAct)
  | .text s, i, .text _ :: rest => some ([.text s], i, rest, [.claim])
  | .el n cs, i, .el _ kids :: rest =>
    match hydL cs i kids with
    | some (out, i', [], log) => some ([.el n out], i', rest, .claim :: log)
    | _ => none
  | .comp true _ _, i, .comment o :: .comment c :: rest =>
    if o = op ∧ c = cl then some ([.comment o, .crossing i, .comment c], i + 1, rest, [.claim, .create, .claim])
    else none
  | .comp false _ tpl, i, .comment o :: rest =>
    if o = op then
      match hydL tpl i rest with
      | some (out, i', .comment c :: rest', log) =>
        if c = cl then some (.comment o :: out ++ [.comment c], i', rest', .claim :: log ++ [.claim])
        else none
      | _ => none
    else none
  | _, _, _ => none

/-- Hydrate the nodes of a list in order (sec-hydrateroot). -/
def hydL : List SNode → Nat → List HNode → Option (List HNode × Nat × List HNode × List HAct)
  | [], i, xs => some ([], i, xs, [])
  | n :: ns, i, xs =>
    match hydN n i xs with
    | some (o1, i1, r1, l1) =>
      match hydL ns i1 r1 with
      | some (o2, i2, r2, l2) => some (o1 ++ o2, i2, r2, l1 ++ l2)
      | none => none
    | none => none
end

/-- The nodes before the opening marker of the root, and the nodes after it (sec-hydrate step 2:
    the hydration start marker). -/
def findStartH : List HNode → Option (List HNode × List HNode)
  | [] => none
  | .comment d :: xs =>
    if d = op then some ([], xs)
    else (findStartH xs).map (fun p => (.comment d :: p.1, p.2))
  | x :: xs => (findStartH xs).map (fun p => (x :: p.1, p.2))

/-- `hydrate` of a root component whose template is `ns` (sec-hydrate, sec-hydrateroot,
    renderer.server.hydrate): find the opening marker, hydrate the template after it, and expect
    the closing marker. The result is the nodes before the root, the nodes of the root (from its
    opening to its closing marker), the nodes after it, and the log. -/
def hydrateRoot (ns : List SNode) (target : List HNode) :
    Option (List HNode × List HNode × List HNode × List HAct) :=
  match findStartH op target with
  | some (before, after) =>
    match hydL op cl ns 0 after with
    | some (out, _, .comment c :: rest, log) =>
      if c = cl then some (before, .comment op :: out ++ [.comment c], rest, log) else none
    | _ => none
  | none => none

/-- `unmount` of a hydrated root (sec-unmount, renderer.mount.unmount, renderer.server.hydrate):
    the nodes of the root, from its opening to its closing marker, are removed. -/
def unmountRoot (r : List HNode × List HNode × List HNode × List HAct) : List HNode :=
  r.1 ++ r.2.2.1

end

mutual
/-- The nodes without comments, at any depth (ssr.output.markers): what remains of a DOM without
    its hydration markers. -/
def stripN : HNode → List HNode
  | .comment _ => []
  | .el n cs => [.el n (stripL cs)]
  | x => [x]

/-- `stripN` of each node of a list (ssr.output.markers). -/
def stripL : List HNode → List HNode
  | [] => []
  | x :: xs => stripN x ++ stripL xs
end

mutual
/-- The crossings of a DOM, at any depth (renderer.server.hydrate). -/
def crossN : HNode → List Nat
  | .crossing i => [i]
  | .el _ cs => crossL cs
  | _ => []

/-- `crossN` of each node of a list (renderer.server.hydrate). -/
def crossL : List HNode → List Nat
  | [] => []
  | x :: xs => crossN x ++ crossL xs
end

mutual
/-- The number of custom renderer components that a client mount creates as crossings: those not
    inside another custom renderer component (renderer.server.hydrate). -/
def crN : SNode → Nat
  | .text _ => 0
  | .el _ cs => crL cs
  | .comp true _ _ => 1
  | .comp false _ tpl => crL tpl

/-- `crN` of each node of a list (renderer.server.hydrate). -/
def crL : List SNode → Nat
  | [] => 0
  | n :: ns => crN n + crL ns
end

/-! ## Theorems -/

theorem stripL_append (a b : List HNode) : stripL (a ++ b) = stripL a ++ stripL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [stripL, ih]

theorem crossL_append (a b : List HNode) : crossL (a ++ b) = crossL a ++ crossL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [crossL, ih]

section
variable (op cl : String)

mutual
/-- Hydrating the server output of a node, followed by any nodes, claims exactly its nodes and
    gives, without markers, the client's mount of the node; the crossings are created in the
    order of the client's mount (renderer.server.hydrate, sec-annex-d-elements-rext). -/
theorem hydN_srv : ∀ (n : SNode) (i : Nat) (rest : List HNode),
    ∃ out log, hydN op cl n i (srvN op cl n ++ rest) = some (out, (cliN n i).2, rest, log) ∧
      stripL out = (cliN n i).1 ∧ log.count .create = crN n ∧ crossL out = crossL (cliN n i).1
  | .text s, i, rest => ⟨[.text s], [.claim], by simp [srvN, hydN, cliN, stripL, stripN, crN, crossL, crossN]⟩
  | .el nm cs, i, rest => by
    obtain ⟨out, log, h, hs, hc, hx⟩ := hydL_srv cs i []
    rw [List.append_nil] at h
    refine ⟨[.el nm out], .claim :: log, ?_, ?_, ?_, ?_⟩
    · simp only [srvN, List.singleton_append, hydN, h, cliN]
    · simp [stripL, stripN, cliN, hs]
    · simp [crN, hc]
    · simp [crossL, crossN, cliN, hx]
  | .comp true _ _, i, rest => ⟨[.comment op, .crossing i, .comment cl], [.claim, .create, .claim],
      by simp [srvN, hydN, cliN, stripL, stripN, crN, crossL, crossN]⟩
  | .comp false sc tpl, i, rest => by
    obtain ⟨out, log, h, hs, hc, hx⟩ := hydL_srv tpl i (.comment cl :: rest)
    refine ⟨.comment op :: out ++ [.comment cl], .claim :: log ++ [.claim], ?_, ?_, ?_, ?_⟩
    · have e : srvN op cl (.comp false sc tpl) ++ rest = .comment op :: (srvL op cl tpl ++ .comment cl :: rest) := by
        simp [srvN]
      rw [e]
      simp only [hydN, ite_true, h, cliN]
    · simp [stripL, stripN, stripL_append, cliN, hs]
    · simp [crN, hc]
    · simp [crossL, crossN, crossL_append, cliN, hx]

/-- `hydN_srv` for a list of nodes (renderer.server.hydrate, sec-annex-d-elements-rext). -/
theorem hydL_srv : ∀ (ns : List SNode) (i : Nat) (rest : List HNode),
    ∃ out log, hydL op cl ns i (srvL op cl ns ++ rest) = some (out, (cliL ns i).2, rest, log) ∧
      stripL out = (cliL ns i).1 ∧ log.count .create = crL ns ∧ crossL out = crossL (cliL ns i).1
  | [], i, rest => ⟨[], [], by simp [srvL, hydL, cliL, stripL, crL, crossL]⟩
  | n :: ns, i, rest => by
    obtain ⟨o1, l1, h1, hs1, hc1, hx1⟩ := hydN_srv n i (srvL op cl ns ++ rest)
    obtain ⟨o2, l2, h2, hs2, hc2, hx2⟩ := hydL_srv ns (cliN n i).2 rest
    refine ⟨o1 ++ o2, l1 ++ l2, ?_, ?_, ?_, ?_⟩
    · simp only [srvL, List.append_assoc, hydL, h1, h2, cliL]
    · simp [stripL_append, hs1, hs2, cliL]
    · simp [List.count_append, hc1, hc2, crL]
    · simp [crossL_append, hx1, hx2, cliL]
end

theorem findStartH_append (before after : List HNode) (hb : findStartH op before = none) :
    findStartH op (before ++ .comment op :: after) = some (before, after) := by
  induction before with
  | nil => simp [findStartH]
  | cons x xs ih =>
    have hxs : findStartH op xs = none := by
      cases x with
      | comment d =>
        simp only [findStartH] at hb
        split at hb
        · simp at hb
        · cases h : findStartH op xs with
          | none => rfl
          | some _ => rw [h] at hb; simp at hb
      | _ =>
        simp only [findStartH] at hb
        cases h : findStartH op xs with
        | none => rfl
        | some _ => rw [h] at hb; simp at hb
    cases x with
    | comment d =>
      have hd : ¬ d = op := by
        intro e; simp [findStartH, e] at hb
      simp [findStartH, hd, ih hxs]
    | _ => simp [findStartH, ih hxs]

/-- **Hydration of content with custom renderer components** (renderer.server.hydrate,
    sec-custom-renderer-hydration, sec-hydrate; sec-annex-d-elements-rext): when the target
    contains, after nodes without an opening marker, the server output of a root component and
    any nodes, `hydrate` succeeds; it claims every server node and creates only the nodes of the
    crossings, one per custom renderer component; without markers, the root is the client's mount
    (each custom renderer component created at its position, across a crossing, as if it were
    mounted). The last two conjuncts (`unmountRoot` leaves the nodes around the root, with no
    crossing) hold by the definitions of `hydN` and `unmountRoot`; `hydrate_cross_unmount`
    (`RendererExtStore.lean`) derives them from `insert` and `getNextSibling`. -/
theorem hydrate_custom_renderer (ns : List SNode) (before after : List HNode)
    (hb : findStartH op before = none) :
    ∃ root log,
      hydrateRoot op cl ns (before ++ (.comment op :: srvL op cl ns ++ [.comment cl]) ++ after) =
        some (before, root, after, log) ∧
      stripL root = (cliL ns 0).1 ∧ log.count .create = crL ns ∧ log.length = log.count .claim + crL ns ∧
      crossL root = crossL (cliL ns 0).1 ∧
      unmountRoot (before, root, after, log) = before ++ after ∧
      crossL (unmountRoot (before, root, after, log)) = crossL before ++ crossL after := by
  obtain ⟨out, log, h, hs, hc, hx⟩ := hydL_srv op cl ns 0 (.comment cl :: after)
  refine ⟨.comment op :: out ++ [.comment cl], log, ?_, ?_, hc, ?_, ?_, rfl, ?_⟩
  · have e : before ++ (.comment op :: srvL op cl ns ++ [.comment cl]) ++ after =
        before ++ .comment op :: (srvL op cl ns ++ .comment cl :: after) := by simp
    rw [e]
    simp only [hydrateRoot, findStartH_append op before _ hb, h, ite_true]
  · simp [stripL, stripN, stripL_append, hs]
  · have hcount : ∀ (l : List HAct), l.length = l.count .claim + l.count .create := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => cases a <;> simp [ih] <;> omega
    rw [hcount log, hc]
  · simp [crossL, crossN, crossL_append, hx]
  · simp [unmountRoot, crossL_append]

end

end SvelteElements.Ext.Hyd
