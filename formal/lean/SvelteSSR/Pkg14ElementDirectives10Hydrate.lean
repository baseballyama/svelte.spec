/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: actions and attachments when a component is
  hydrated (sec-use-directive-hydration, sec-attach-tag-hydration).

  The client is the page of 14-element-directives-09 (`SvelteRender/Pkg14ElementDirectives09.lean`): templates `T`
  with `use:` directives and attach tags on elements, on `<svelte:element>` and on the special elements, in blocks
  and components; `mk` creates the nodes of a template, `insert` and `flush` complete the mount, `setPage` is a
  change of the state with the re-evaluation of blocks and attachments, and `unmountPage` the end. This file adds

  * `srv`: the server output of a template, DOM nodes with comments as hydration markers;
  * `label`: the document that the page has before hydration, from the nodes that the HTML parser makes: each element
    has an identity, a number. Text nodes are left out: which Text node is claimed for which text is in
    18-ssr-hydration-05;
  * `hy`: hydration, which is written like `mk`, but takes for each element the next element of the document at a
    cursor, with its content, and checks the markers. It is `none` on a mismatch (sec-hydration-mismatch);
  * `hydratePage`: HydrateRoot, after which the flush is that of the mount.

  A directive `Dir` is a function of the scope to the label of the function that it applies, so an attachment
  under a Symbol key of a spread object, of which ApplySpreadAttributes applies the last one
  (sec-applyspreadattributes), is a `Dir` too, and the theorems are about it as about an attach tag. Spread
  attributes are applied before the content of the element (sec-instantiateregularelement step 5), so such an
  element has `first := true`. An element with both a spread attachment and a `use:` directive or attach tag is modelled
  only if its content has no other host: its directives are then a list with the spread attachments first.

  The theorems are in `Pkg14ElementDirectives10HydrateThm.lean`.
-/
import SvelteSSR.RoundTrip
import SvelteSSR.Server
import SvelteRender.Pkg14ElementDirectives09

namespace SvelteSSR.Pkg14ElementDirectives10.Hyd

open SvelteRender (Ns EData)
open SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## The server output -/

/-- The marker that opens a block or a component. -/
def openM : Str := ['[']
/-- The marker that closes a block or a component. -/
def closeM : Str := [']']
/-- The marker before a branch of a block. -/
def itemM : Str := ['!']

/-- Adjacent texts are one text in the document. -/
def joinT : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | x :: l => match x, joinT l with
    | .text a, .text b :: l' => .text (a ++ b) :: l'
    | x, l' => x :: l'

/-- The server output of a template in a scope. Actions, attachments and special elements give nothing
    (use.server, attach.server). -/
def srv : T V σ → σ → List (DNode Unit)
  | .nil, _ => []
  | .seq a b, s => srv a s ++ srv b s
  | .text f, s => if f s = "" then [] else [.text (f s).toList]
  | .el _ ns tag data _ c, s => [.element ns tag.toList (dAttrs (data s)) [] (joinT (srv c s))]
  | .special _ _, _ => []
  | .block sel body, s =>
    .comment openM :: ((sel s).flatMap fun p => .comment itemM :: srv (body p.1) p.2) ++ [.comment closeM]
  | .comp props _ _ c, s => .comment openM :: srv c (props s) ++ [.comment closeM]

/-- The server output of a page. -/
def serve (t : T V σ) (s : σ) : List (DNode Unit) := joinT (srv t s)

/-! ## The document before hydration -/

/-- A node of the document, other than a Text node: a comment, or an element with its identity. -/
inductive HN where
  | comment (s : Str)
  | el (id : Nat) (ns : Ns) (tag : Str) (kids : List HN)

mutual
/-- The node with identities for its elements, in document order from `k` on, and the next one. -/
def labN (k : Nat) : DNode Unit → List HN × Nat
  | .comment d => ([.comment d], k)
  | .element ns n _ _ ks => ([.el k ns n (label (k + 1) ks).1], (label (k + 1) ks).2)
  | _ => ([], k)
/-- `labN` of each node of a list. -/
def label (k : Nat) : List (DNode Unit) → List HN × Nat
  | [] => ([], k)
  | x :: xs => ((labN k x).1 ++ (label (labN k x).2 xs).1, (label (labN k x).2 xs).2)
end

mutual
/-- The identities of the elements of a node, in document order. -/
def HN.ids : HN → List Nat
  | .comment _ => []
  | .el i _ _ ks => i :: hids ks
/-- The identities of the elements of nodes, in document order. -/
def hids : List HN → List Nat
  | [] => []
  | x :: xs => x.ids ++ hids xs
end

/-! ## Hydration -/

/-- The state of the page (`Pkg14ElementDirectives09.St`). -/
abbrev PSt (V : Type) := SvelteRender.Pkg14ElementDirectives09.St V

/-- The result of the hydration of a part: its nodes, the rest of the siblings at the cursor, and the state;
    `none` is a mismatch. -/
abbrev Res (α V : Type) := Option (α × List HN × PSt V)

/-- The branches of a block, each after its marker. -/
def hyItems {κ : Type} (f : Key V × κ → List HN → PSt V → Res (N V σ) V) :
    List (Key V × κ) → List HN → PSt V → Res (List (Key V × N V σ)) V
  | [], c, S => some ([], c, S)
  | p :: ps, c, S => match c with
    | .comment m :: r => if m = itemM then
        (f p r S).bind fun x => (hyItems f ps x.2.1 x.2.2).bind fun y => some ((p.1, x.1) :: y.1, y.2)
      else none
    | _ => none

/-- What is between an opening and a closing marker. -/
def between {α : Type} (c : List HN) (f : List HN → Res α V) : Res α V :=
  match c with
  | .comment m :: r => if m = openM then
      (f r).bind fun x => match x.2.1 with
        | .comment m' :: r' => if m' = closeM then some (x.1, r', x.2.2) else none
        | _ => none
    else none
  | _ => none

/-- Hydration of a template at a cursor (sec-hydrateroot step 2, sec-hydration-repairs). An element is the element at
    the cursor, whose content its template claims completely; it gets the attributes of the client, and its
    actions and attachments are due, as those of a new element. The special elements and the component instances
    have no node of their own and get new identities. -/
def hy : T V σ → σ → List HN → PSt V → Res (N V σ) V
  | .nil, _, c, S => some (.nil, c, S)
  | .seq a b, s, c, S => (hy a s c S).bind fun x => (hy b s x.2.1 x.2.2).bind fun y => some (.seq x.1 y.1, y.2)
  | .text f, s, c, S => some (.text (f s), c, S)
  | .el first ns tag data dirs c', s, c, S => match c with
    | .el id ns' tag' ks :: r =>
      if ns' = ns ∧ tag' = tag.toList then
        (hy c' s ks S).bind fun x =>
          if x.2.1.isEmpty then some (.el first id ns tag (data s) (mkDirs s 0 dirs) x.1, r, x.2.2) else none
      else none
    | _ => none
  | .special t dirs, s, c, S => some (.special S.next t (mkDirs s 0 dirs), c, { S with next := S.next + 1 })
  | .block sel body, s, c, S =>
    (between c fun r => hyItems (fun p r S => hy (body p.1) p.2 r S) (sel s) r S).bind fun x =>
      some (.block (N.ofList x.1), x.2)
  | .comp props pre effs c', s, c, S =>
    (between c fun r => hy c' (props s) r { S with
      next := S.next + 1
      log := S.log ++ pre.map (fun l => ⟨.pre S.next l, false, none⟩) }).bind fun x =>
        some (.comp S.next pre effs true x.1, x.2)

/-- The page after hydration over the nodes `D` of the target, before the flush; `next` is a number that is not
    the identity of a node. All nodes of the target have to be claimed. -/
def claimPage (t : T V σ) (s : σ) (D : List HN) (next : Nat) : Option (Page V σ) :=
  (hy t s D ⟨next, [], [], []⟩).bind fun x => if x.2.1.isEmpty then some ⟨x.1, insert x.1 x.2.2⟩ else none

/-- `hydrate` and the flush (sec-hydrate). -/
def hydratePage (t : T V σ) (s : σ) (D : List HN) (next : Nat) : Option (Page V σ) := (claimPage t s D next).map flush

/-- The changes of the state after `hydrate`, as `run` after a mount. -/
def hydrateRun [DecidableEq V] (t : T V σ) (s : σ) (D : List HN) (next : Nat) (ss : List σ) : Option (Page V σ) :=
  (hydratePage t s D next).map fun p => ss.foldl (fun p s => setPage t s p) p

/-- The document for the text `html`: the nodes of the HTML parser, with identities from 0 on, and the number of
    its elements. -/
def docOf (html : Str) : List HN × Nat := label 0 (parseHtml html)

end SvelteSSR.Pkg14ElementDirectives10.Hyd
