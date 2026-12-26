/-
  Annex D.7 (SvelteSSR), package 08-async-10: hydration of async content at the level of nodes
  (sec-async-hydration: async.hydrate.resolved, async.hydrate.pending).

  A template (`Node`) has text runs, elements with attributes, blocks, and boundaries with a `pending` snippet. An
  expression is known when the component is created, or it is an async expression (`Ex.wait`), whose value comes with
  the settlement of its run. Three functions work on templates:

  * `srvL` is the output of an awaited `render()` (sec-async-server): each async expression has the value with which
    it was fulfilled on the server, and a boundary with a `pending` snippet is that snippet;
  * `claimL` hydrates a template over server-rendered nodes, at a cursor. Text runs and elements claim their nodes at
    once, and what an async expression gives them is set when it settles. A block whose expression is async cannot be
    created yet: it keeps its range of server nodes (`Inst.held`). A boundary with a `pending` snippet hydrates the
    snippet and leaves the creation of its content to a microtask (`Inst.todo`);
  * `mkL` creates a template apart from the document, which is what happens to the content of such a boundary.

  `setL` is the settlement of the runs of an async expression, and `micL` the microtask. They change the document only by
  operations that name nodes by their identities (`Op` of package 16-special-elements-07), so the place of each change in the
  document is a theorem and not part of the definition (`Pkg08Async10Doc.lean`).

  Hydration markers are implementation-defined (Annex E). The model writes a comment before each text run and comments
  around each block and boundary, and the one that opens a boundary says that the `pending` snippet follows.
-/
import SvelteSSR.Pkg16SpecialElements07Upd
import SvelteSSR.RoundTrip

namespace SvelteSSR.Pkg08Async10

open SvelteRender.Pkg16SpecialElements06 (Val)
open Pkg16SpecialElements07 (DN Op D er erL idsT idsF homT homF homs touches markT markF pruneT pruneL numT numF tagText)

/-! ## Templates -/

/-- The name of an async expression (sec-async-expressions). -/
abbrev Name := String

/-- An expression: a value that is known when the component is created, or an async expression. -/
inductive Ex where
  | known (v : Val)
  | wait (a : Name)
deriving Repr, DecidableEq

/-- A part of a text run or of the value of an attribute. -/
inductive Part where
  | txt (s : Str)
  | tag (e : Ex)
deriving Repr, DecidableEq

/-- A node of a template. The content of a `block` depends on the value of its expression: the selected branch of an if
    or await block, the items of an each block, the content of a key block, or the rest of a fragment after a const tag
    or of a component after a script step (sec-async-template-instantiation). `boundary` is a `svelte:boundary` with a
    `pending` snippet; one without it is its content (sec-svelte-boundary). -/
inductive Node where
  | text (p : List Part)
  | el (tag : Str) (ats : List (Str × List Part)) (cs : List Node)
  | block (e : Ex) (body : Val → List Node)
  | boundary (pending content : List Node)

/-- The outcome of the async expressions: the value with which each is fulfilled. -/
abbrev Out := Name → Val

/-- The value of an expression. -/
def Ex.val (E : Out) : Ex → Val
  | .known v => v
  | .wait a => E a

/-- The text of a text run or of an attribute (sec-expression-tag). -/
def textE (E : Out) : List Part → Str
  | [] => []
  | .txt s :: ps => s ++ textE E ps
  | .tag e :: ps => tagText (e.val E) ++ textE E ps

/-- The attributes of an element. -/
def attrsE (E : Out) (ats : List (Str × List Part)) : List (Str × Str) := ats.map fun a => (a.1, textE E a.2)

/-! ## Hydration markers -/

/-- Before the nodes of the component in the target. -/
def rO : Str := ['r']
/-- Before a text run. -/
def tO : Str := ['t']
/-- Before the content of a block. -/
def bO : Str := ['[']
/-- Before the content of a boundary with a `pending` snippet. -/
def pO : Str := ['[', '!']
/-- After the content of a block, of a boundary and of the component. -/
def bC : Str := [']']

/-! ## The server -/

mutual
/-- The output of an awaited render (async.ssr.await-render, async.ssr.pending). -/
def srvN (E : Out) : Node → List D
  | .text p => [.comment tO, .text (textE E p)]
  | .el t ats cs => [.element .html t (attrsE E ats) [] (srvL E cs)]
  | .block e b => .comment bO :: srvL E (b (e.val E)) ++ [.comment bC]
  | .boundary sn _ => .comment pO :: srvL E sn ++ [.comment bC]
/-- `srvN` for a list. -/
def srvL (E : Out) : List Node → List D
  | [] => []
  | x :: xs => srvN E x ++ srvL E xs
end

mutual
/-- What the client shows for a template once all async work has settled: the content of every boundary
    (async.pending.initial). -/
def fullN (E : Out) : Node → List D
  | .text p => [.comment tO, .text (textE E p)]
  | .el t ats cs => [.element .html t (attrsE E ats) [] (fullL E cs)]
  | .block e b => .comment bO :: fullL E (b (e.val E)) ++ [.comment bC]
  | .boundary _ ct => .comment pO :: fullL E ct ++ [.comment bC]
/-- `fullN` for a list. -/
def fullL (E : Out) : List Node → List D
  | [] => []
  | x :: xs => fullN E x ++ fullL E xs
end

/-! ## Instances -/

/-- A part of a text or of an attribute on the client: its text, or a pending run. -/
inductive Slot where
  | got (s : Str)
  | run (a : Name)
deriving Repr, DecidableEq

/-- A part when it is created: an async expression starts a run. -/
def slot : Part → Slot
  | .txt s => .got s
  | .tag (.known v) => .got (tagText v)
  | .tag (.wait a) => .run a

/-- The names of the pending runs. -/
def runs : List Slot → List Name
  | [] => []
  | .got _ :: l => runs l
  | .run a :: l => a :: runs l

/-- The text of the parts that are there. -/
def join : List Slot → Str
  | [] => []
  | .got s :: l => s ++ join l
  | .run _ :: l => join l

/-- The settlement of the runs of `a` with the value `v`. -/
def fill (a : Name) (v : Val) : List Slot → List Slot
  | [] => []
  | .got s :: l => .got s :: fill a v l
  | .run b :: l => (if b = a then .got (tagText v) else .run b) :: fill a v l

/-- The parts of the attributes of an element. -/
abbrev ASlots := List (Str × List Slot)

/-- The attributes when they are created. -/
def aslot (ats : List (Str × List Part)) : ASlots := ats.map fun a => (a.1, a.2.map slot)
/-- The pending runs of attributes. -/
def aruns (l : ASlots) : List Name := l.flatMap fun a => runs a.2
/-- The attributes with the texts that are there. -/
def ajoin (l : ASlots) : List (Str × Str) := l.map fun a => (a.1, join a.2)
/-- A settlement for attributes. -/
def afill (a : Name) (v : Val) (l : ASlots) : ASlots := l.map fun x => (x.1, fill a v x.2)

/-- An instance on the client. Numbers are identities of nodes: `o` and `c` are the markers around a block or boundary.

    * `text`: the marker, the Text node, the data that it has, and its parts;
    * `el`: an element with the attributes that it has and their parts;
    * `grp`: a block or boundary whose content is there;
    * `held`: a block that waits for the run of `a`, with its range of server nodes, which nothing has claimed;
    * `wait`: such a block that is created and not hydrated;
    * `todo`: a boundary that shows its hydrated `pending` snippet, and whose content is not created yet;
    * `apart`: a boundary that shows its `pending` snippet, with its content apart from the document. -/
inductive Inst where
  | text (i j : Nat) (s : Str) (sl : List Slot)
  | el (i : Nat) (tag : Str) (as : List (Str × Str)) (sl : ASlots) (cs : List Inst)
  | grp (o c : Nat) (m : Str) (cs : List Inst)
  | held (o c : Nat) (a : Name) (body : Val → List Node) (X : List DN)
  | wait (o c : Nat) (a : Name) (body : Val → List Node)
  | todo (o c : Nat) (pending : List Inst) (content : List Node)
  | apart (o c : Nat) (pending content : List Inst)

mutual
/-- The nodes that an instance has in the document, at its position. -/
def view : Inst → List DN
  | .text i j s _ => [.com i tO, .text j s]
  | .el i t as _ cs => [.el i t as (viewL cs)]
  | .grp o c m cs => .com o m :: viewL cs ++ [.com c bC]
  | .held o c _ _ X => .com o bO :: X ++ [.com c bC]
  | .wait o c _ _ => [.com o bO, .com c bC]
  | .todo o c ks _ => .com o pO :: viewL ks ++ [.com c bC]
  | .apart o c ks _ => .com o pO :: viewL ks ++ [.com c bC]
/-- `view` for a list. -/
def viewL : List Inst → List DN
  | [] => []
  | x :: xs => view x ++ viewL xs
end

mutual
/-- The pending runs that a boundary around the instance waits for: not those in the content of a boundary inside it
    (async.pending.nearest). -/
def pend : Inst → List Name
  | .text _ _ _ sl => runs sl
  | .el _ _ _ sl cs => aruns sl ++ pendL cs
  | .grp _ _ _ cs => pendL cs
  | .held _ _ a _ _ => [a]
  | .wait _ _ a _ => [a]
  | .todo _ _ ks _ => pendL ks
  | .apart _ _ ks _ => pendL ks
/-- `pend` for a list. -/
def pendL : List Inst → List Name
  | [] => []
  | x :: xs => pend x ++ pendL xs
end

mutual
/-- All pending runs of an instance. -/
def allN : Inst → List Name
  | .text _ _ _ sl => runs sl
  | .el _ _ _ sl cs => aruns sl ++ allL cs
  | .grp _ _ _ cs => allL cs
  | .held _ _ a _ _ => [a]
  | .wait _ _ a _ => [a]
  | .todo _ _ ks _ => allL ks
  | .apart _ _ ks ms => allL ks ++ allL ms
/-- `allN` for a list. -/
def allL : List Inst → List Name
  | [] => []
  | x :: xs => allN x ++ allL xs
end

mutual
/-- Whether a boundary has not created its content yet. -/
def todoN : Inst → Bool
  | .text .. | .held .. | .wait .. => false
  | .el _ _ _ _ cs => todoL cs
  | .grp _ _ _ cs => todoL cs
  | .todo .. => true
  | .apart _ _ ks ms => todoL ks || todoL ms
/-- `todoN` for a list. -/
def todoL : List Inst → Bool
  | [] => false
  | x :: xs => todoN x || todoL xs
end

/-! ## Creating content -/

/-- The data of a Text node when it is created: nothing before its async expressions have settled. -/
def first (sl : List Slot) : Str := if runs sl = [] then join sl else []

mutual
/-- Creates a node apart from the document, with new identities from `n` (sec-createboundarycontent). An inner boundary shows its
    `pending` snippet when its content has pending async work (async.pending.initial, async.pending.only-if-pending). -/
def mkN : Node → Nat → Inst × Nat
  | .text p, n => (.text n (n + 1) (first (p.map slot)) (p.map slot), n + 2)
  | .el t ats cs, n => (.el n t (if aruns (aslot ats) = [] then ajoin (aslot ats) else []) (aslot ats) (mkL cs (n + 1)).1, (mkL cs (n + 1)).2)
  | .block (.known v) b, n => (.grp n (n + 1) bO (mkL (b v) (n + 2)).1, (mkL (b v) (n + 2)).2)
  | .block (.wait a) b, n => (.wait n (n + 1) a b, n + 2)
  | .boundary sn ct, n =>
    if pendL (mkL ct (n + 2)).1 = [] then (.grp n (n + 1) pO (mkL ct (n + 2)).1, (mkL ct (n + 2)).2)
    else (.apart n (n + 1) (mkL sn (mkL ct (n + 2)).2).1 (mkL ct (n + 2)).1, (mkL sn (mkL ct (n + 2)).2).2)
/-- `mkN` for a list. -/
def mkL : List Node → Nat → List Inst × Nat
  | [], n => ([], n)
  | x :: xs, n => ((mkN x n).1 :: (mkL xs (mkN x n).2).1, (mkL xs (mkN x n).2).2)
end

/-! ## Hydration -/

/-- The nodes up to the marker that closes the current block, `d` blocks deep, the identity of that marker, and the nodes
    after it: the range that an async block skips (sec-async-hydration). -/
def cut : Nat → List DN → Option (List DN × Nat × List DN)
  | _, [] => none
  | d, .com i m :: X =>
    if m = bO ∨ m = pO then (cut (d + 1) X).map fun r => (.com i m :: r.1, r.2)
    else if m = bC then
      match d with
      | 0 => some ([], i, X)
      | d + 1 => (cut d X).map fun r => (.com i m :: r.1, r.2)
    else (cut d X).map fun r => (.com i m :: r.1, r.2)
  | d, x :: X => (cut d X).map fun r => (x :: r.1, r.2)

/-- What claiming gives: the instances, the nodes after them, the next new identity, and the operations. -/
structure Claim (α : Type) where
  is : α
  rest : List DN
  n : Nat
  ops : List Op

mutual
/-- Hydrates a node over the server-rendered nodes at the cursor; `none` is a hydration mismatch
    (sec-hydration-mismatch). Text data and attributes that are known and different are repaired
    (sec-hydration-repairs); the server writes no Text node for an empty text, so it is created. -/
def claimN : Node → List DN → Nat → Option (Claim Inst)
  | .text p, .com i m :: X, n =>
    if m = tO then
      match X with
      | .text j s :: X' =>
        if runs (p.map slot) = [] ∧ s ≠ join (p.map slot) then
          some ⟨.text i j (join (p.map slot)) (p.map slot), X', n, [.text j (join (p.map slot))]⟩
        else some ⟨.text i j s (p.map slot), X', n, []⟩
      | X => some ⟨.text i n (first (p.map slot)) (p.map slot), X, n + 1, [.after i [.text n (first (p.map slot))]]⟩
    else none
  | .el _ ats cs, .el i t as Y :: X, n =>
    match claimL cs Y n with
    | some ⟨ks, [], n', ops⟩ =>
      if aruns (aslot ats) = [] ∧ as ≠ ajoin (aslot ats) then
        some ⟨.el i t (ajoin (aslot ats)) (aslot ats) ks, X, n', ops ++ [.attrs i (ajoin (aslot ats))]⟩
      else some ⟨.el i t as (aslot ats) ks, X, n', ops⟩
    | _ => none
  | .block (.known v) b, .com o m :: X, n =>
    if m = bO then
      match claimL (b v) X n with
      | some ⟨ks, .com c m' :: X', n', ops⟩ => if m' = bC then some ⟨.grp o c bO ks, X', n', ops⟩ else none
      | _ => none
    else none
  | .block (.wait a) b, .com o m :: X, n =>
    if m = bO then
      match cut 0 X with
      | some (Y, c, X') => some ⟨.held o c a b Y, X', n, []⟩
      | none => none
    else none
  | .boundary sn ct, .com o m :: X, n =>
    if m = pO then
      match claimL sn X n with
      | some ⟨ks, .com c m' :: X', n', ops⟩ => if m' = bC then some ⟨.todo o c ks ct, X', n', ops⟩ else none
      | _ => none
    else none
  | _, _, _ => none
/-- `claimN` for a list. -/
def claimL : List Node → List DN → Nat → Option (Claim (List Inst))
  | [], X, n => some ⟨[], X, n, []⟩
  | x :: xs, X, n =>
    match claimN x X n with
    | none => none
    | some a =>
      match claimL xs a.rest a.n with
      | none => none
      | some b => some ⟨a.is :: b.is, b.rest, b.n, a.ops ++ b.ops⟩
end

/-! ## Settlements and microtasks -/

/-- A changed instance: the next new identity, the operations on the document, and whether there was no hydration
    mismatch. -/
structure Res (α : Type) where
  is : α
  n : Nat
  ops : List Op
  ok : Bool

/-- A boundary with the hydrated or created `pending` snippet `ks` and the content `ms`, which is apart from the document: when the
    content has no pending async work, the snippet is removed and the content inserted at its place
    (sec-createboundarycontent, step 5). -/
def reveal (o c : Nat) (ks ms : List Inst) : Inst × List Op :=
  if pendL ms = [] then (.grp o c pO ms, [.del (idsF (viewL ks)), .after o (viewL ms)]) else (.apart o c ks ms, [])

mutual
/-- The pending runs of `a` settle with the value `v`. What waits for them is created, or hydrated over its range of
    server nodes. Operations on content that is apart from the document are not operations on the document. -/
def setN (a : Name) (v : Val) : Inst → Nat → Res Inst
  | .text i j s sl, n =>
    if runs (fill a v sl) = [] ∧ s ≠ join (fill a v sl) then
      ⟨.text i j (join (fill a v sl)) (fill a v sl), n, [.text j (join (fill a v sl))], true⟩
    else ⟨.text i j s (fill a v sl), n, [], true⟩
  | .el i t as sl cs, n =>
    if aruns (afill a v sl) = [] ∧ as ≠ ajoin (afill a v sl) then
      ⟨.el i t (ajoin (afill a v sl)) (afill a v sl) (setL a v cs n).is, (setL a v cs n).n,
        (setL a v cs n).ops ++ [.attrs i (ajoin (afill a v sl))], (setL a v cs n).ok⟩
    else ⟨.el i t as (afill a v sl) (setL a v cs n).is, (setL a v cs n).n, (setL a v cs n).ops, (setL a v cs n).ok⟩
  | .grp o c m cs, n => ⟨.grp o c m (setL a v cs n).is, (setL a v cs n).n, (setL a v cs n).ops, (setL a v cs n).ok⟩
  | .held o c b body X, n =>
    if b = a then
      match claimL (body v) X n with
      | some ⟨ks, [], n', ops⟩ => ⟨.grp o c bO ks, n', ops, true⟩
      | _ => ⟨.held o c b body X, n, [], false⟩
    else ⟨.held o c b body X, n, [], true⟩
  | .wait o c b body, n =>
    if b = a then ⟨.grp o c bO (mkL (body v) n).1, (mkL (body v) n).2, [.after o (viewL (mkL (body v) n).1)], true⟩
    else ⟨.wait o c b body, n, [], true⟩
  | .todo o c ks ct, n => ⟨.todo o c (setL a v ks n).is ct, (setL a v ks n).n, (setL a v ks n).ops, (setL a v ks n).ok⟩
  | .apart o c ks ms, n =>
    let r := setL a v ks n
    let q := setL a v ms r.n
    ⟨(reveal o c r.is q.is).1, q.n, r.ops ++ (reveal o c r.is q.is).2, r.ok && q.ok⟩
/-- `setN` for a list. -/
def setL (a : Name) (v : Val) : List Inst → Nat → Res (List Inst)
  | [], n => ⟨[], n, [], true⟩
  | x :: xs, n =>
    let r := setN a v x n
    let q := setL a v xs r.n
    ⟨r.is :: q.is, q.n, r.ops ++ q.ops, r.ok && q.ok⟩
end

mutual
/-- The microtask after a hydration: each boundary with a hydrated `pending` snippet creates its content
    (async.hydrate.pending). -/
def micN : Inst → Nat → Res Inst
  | .el i t as sl cs, n => ⟨.el i t as sl (micL cs n).is, (micL cs n).n, (micL cs n).ops, (micL cs n).ok⟩
  | .grp o c m cs, n => ⟨.grp o c m (micL cs n).is, (micL cs n).n, (micL cs n).ops, (micL cs n).ok⟩
  | .todo o c ks ct, n =>
    let r := micL ks n
    let q := mkL ct r.n
    ⟨(reveal o c r.is q.1).1, q.2, r.ops ++ (reveal o c r.is q.1).2, r.ok⟩
  | .apart o c ks ms, n => ⟨.apart o c (micL ks n).is ms, (micL ks n).n, (micL ks n).ops, (micL ks n).ok⟩
  | x, n => ⟨x, n, [], true⟩
/-- `micN` for a list. -/
def micL : List Inst → Nat → Res (List Inst)
  | [], n => ⟨[], n, [], true⟩
  | x :: xs, n =>
    let r := micN x n
    let q := micL xs r.n
    ⟨r.is :: q.is, q.n, r.ops ++ q.ops, r.ok && q.ok⟩
end

/-! ## The page -/

/-- The children of the target, the instances of the component, the next new identity, the operations so far, and whether
    there was no hydration mismatch. -/
structure World where
  doc : List DN
  is : List Inst
  n : Nat
  log : List Op := []
  ok : Bool := true

/-- What happens after `hydrate` has returned: a microtask, or the settlement of the pending runs of an async
    expression with a value. -/
inductive Ev where
  | micro
  | settle (a : Name) (v : Val)
deriving Repr, DecidableEq

/-- Applies a change of the instances. -/
def World.go (W : World) (r : Res (List Inst)) : World :=
  { doc := homs r.ops W.doc, is := r.is, n := r.n, log := W.log ++ r.ops, ok := W.ok && r.ok }

/-- One event. -/
def World.step (W : World) : Ev → World
  | .micro => W.go (micL W.is W.n)
  | .settle a v => W.go (setL a v W.is W.n)

/-- The nodes before the marker of the component, and those after it (sec-hydrate). -/
def findRoot : List DN → Option (List DN)
  | [] => none
  | .com _ m :: X => if m = rO then some X else findRoot X
  | _ :: X => findRoot X

/-- `hydrate(component, { target })` (sec-hydrate), where `D` are the children of the target; new nodes get identities from `n`. -/
def hydrate (ns : List Node) (D : List DN) (n : Nat) : World :=
  match findRoot D with
  | none => ⟨D, [], n, [], false⟩
  | some X =>
    match claimL ns X n with
    | some ⟨is, .com _ m :: _, n', ops⟩ => if m = bC then ⟨homs ops D, is, n', ops, true⟩ else ⟨D, [], n, [], false⟩
    | _ => ⟨D, [], n, [], false⟩

/-- The page after events. -/
def World.run (W : World) (evs : List Ev) : World := evs.foldl World.step W

/-- The document that the browser makes of the server output between the markers of the component, with an identity for
    each node. -/
def outOf (E : Out) (ns : List Node) : List D := .comment rO :: pruneL (srvL E ns) ++ [.comment bC]

mutual
/-- A parsed node; all identities are 0. -/
def dom : D → DN
  | .text s => .text 0 s
  | .comment s => .com 0 s
  | .element _ t as _ cs => .el 0 t as (doms cs)
  | .raw h => .text 0 h
/-- `dom` for a list. -/
def doms : List D → List DN
  | [] => []
  | x :: xs => dom x :: doms xs
end

/-- The children of a target that contains the HTML of an awaited render, with identities from 0. -/
def target (E : Out) (ns : List Node) : List DN × Nat := numF 0 (doms (parseHtml (serList (outOf E ns))))

end SvelteSSR.Pkg08Async10
