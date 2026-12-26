/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: `svelte:head` and `document.title` on the
  client (sec-svelte-head-client, sec-svelte-head-title-client, sec-svelte-head-order).

  A page (`World`) has two containers, `document.head` (the node 0) and the target of the mounts (the node 1),
  with the list of their child nodes, like every element that the program creates. The program changes these
  lists only as the DOM does: a node is inserted before another one, wherever that is (`before`), nodes are
  removed (`remove`), and a node is appended to `document.head` or to the target. So it is a theorem, and not a
  part of the definitions, that the content of a `svelte:head` element stays where it is
  (`SvelteRender/Pkg16SpecialElements06Inv.lean`).

  * `mkN`, `mkL`, `mkHeads` are InstantiateFragment (sec-instantiatefragment) and InstantiateHead
    (sec-instantiatehead): a component instantiates its `svelte:head` first, which appends an anchor to
    `document.head` and inserts the content before it. The title elements of a fragment are instantiated after its
    other nodes (sec-svelte-head-title-server); each creates an effect (sec-instantiatetitleelement).
  * `World.flush` runs the effects (sec-flush). The traversal of the effect tree (sec-traverseeffecttree) runs the
    block effects that read state that has changed (`loopB`), which destroy, create and move branches, and collects the
    effects of title elements that have to run: a new one when it is created (sec-createeffect step 4.a), another
    one when the traversal is at it. Then these run, in the order of the collection (sec-runusereffects), and assign
    `document.title`.
  * `World.mount` and `World.unmount` create and destroy a component instance. A mount may be a hydration of a
    page whose head has the server output.

  JavaScript is not formalized: an expression is a program that reads variables and then gives a value (`Rd`), so a
  read may depend on the values read before it. A variable has a version, which an assignment of another value
  changes; an effect records the versions of the variables that it read. An expression tag of a title is read by the
  effect directly, or through a derived (`memo`), whose change is a change of its value: the implementation may
  choose (svelte-head.title.client-unchanged), and the theorems hold for every choice.

  Simplifications: see spec/93-annex-d-formal/06-render.md.
-/

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Values and expressions -/

/-- A JavaScript value. An object is the String that ToString gives for it. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | obj (s : String)
  deriving DecidableEq, Repr

/-- ToString (ECMA-262). -/
def Val.toStr : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => s
  | .obj s => s

/-- Undefined or null (svelte-head.title.nullish). -/
def Val.nullish : Val → Bool
  | .undef | .null => true
  | _ => false

/-- `v ?? ''` (svelte-head.title.nullish). -/
def Val.orEmpty (v : Val) : Val := if v.nullish then .str "" else v

/-- An expression: it gives a value, or reads a variable and goes on with its value. -/
inductive Rd (α : Type) where
  | ret (a : α)
  | read (x : Nat) (k : Val → Rd α)

variable {α : Type}

/-- The value of an expression. -/
def Rd.eval (vals : Nat → Val) : Rd α → α
  | .ret a => a
  | .read x k => (k (vals x)).eval vals

/-- The variables that an evaluation reads, in order. -/
def Rd.reads (vals : Nat → Val) : Rd α → List Nat
  | .ret _ => []
  | .read x k => x :: (k (vals x)).reads vals

/-- The variables, with their versions (sec-internalset: an assignment of another value makes a new version). -/
structure Env where
  vals : Nat → Val
  vers : Nat → Nat

/-- An assignment (sec-internalset): the same value changes nothing. -/
def Env.set (E : Env) (x : Nat) (v : Val) : Env :=
  if E.vals x = v then E else
    ⟨fun y => if y = x then v else E.vals y, fun y => if y = x then E.vers y + 1 else E.vers y⟩

/-- The dependencies that an effect records for the variables `xs` (sec-commitdependencies). -/
def stampR (E : Env) (xs : List Nat) : List (Nat × Nat) := xs.map fun x => (x, E.vers x)

/-- A dependency has changed (sec-isdirty). -/
def dirtyD (E : Env) (ds : List (Nat × Nat)) : Bool := ds.any fun d => E.vers d.1 != d.2

/-! ## Templates -/

/-- A part of the content of a title element (sec-svelte-head-title): text, or an expression tag, which the
    effect reads directly or through a derived. -/
inductive Part where
  | txt (s : String)
  | tag (memo : Bool) (e : Rd Val)

/-- What a part contributes to the title text (svelte-head.title.nullish). -/
def Part.text (vals : Nat → Val) : Part → String
  | .txt s => s
  | .tag _ e => (e.eval vals).orEmpty.toStr

/-- The title text of a title element (sec-svelte-head-title). -/
def titleText (vals : Nat → Val) : List Part → String
  | [] => ""
  | p :: ps => p.text vals ++ titleText vals ps

/-- The variables that the title text reads (svelte-head.title.client-unchanged). -/
def titleReads (vals : Nat → Val) (t : List Part) : List Nat :=
  t.flatMap fun
    | .txt _ => []
    | .tag _ e => e.reads vals

/-- A node of a template. `el` is an element with an attribute or a text that identifies it. `title` is a title element. A
    `block` has a branch for each key that its expression gives: an if block has the key of the branch
    that it shows, an each block the keys of its items, a key block one key for each value, and a dynamic component the
    key of the component. `comp` is a component element with the template of the component, whose expressions read the
    variables through its props; `head` is a `svelte:head` element, at the top level of such a template. -/
inductive Node where
  | el (lab : String) (cs : List Node)
  | title (t : List Part)
  | block (sel : Rd (List Nat)) (body : Nat → List Node)
  | comp (body : List Node)
  | head (content : List Node)

/-! ## Instances -/

/-- What an effect of a title element knows after a run: the versions of the variables that it read directly, the
    values of its deriveds, and the text that it assigned. -/
structure Rec where
  deps : List (Nat × Nat)
  memos : List Val
  text : String
  deriving DecidableEq

/-- The values of the deriveds of a title element. -/
def memosOf (vals : Nat → Val) (t : List Part) : List Val :=
  t.flatMap fun
    | .tag true e => [e.eval vals]
    | _ => []

/-- The variables that the effect of a title element reads directly. -/
def directReads (vals : Nat → Val) (t : List Part) : List Nat :=
  t.flatMap fun
    | .tag false e => e.reads vals
    | _ => []

/-- What a run records. -/
def record (E : Env) (t : List Part) : Rec :=
  ⟨stampR E (directReads E.vals t), memosOf E.vals t, titleText E.vals t⟩

/-- The effect of a title element has to run: it has not run yet, or a signal that it read has changed
    (sec-isdirty). -/
def needsRun (E : Env) (t : List Part) : Option Rec → Bool
  | none => true
  | some r => dirtyD E r.deps || r.memos != memosOf E.vals t

/-- What an instance is. An element is a node `n` whose last child is the anchor `e`. A title element has a number
    and the record of its last run. A block has an anchor `b`, after its branches. A branch has its key. A component
    instance has a number. `seg` is an instantiated `svelte:head` element with its anchor, the last node of its
    content (sec-instantiatehead); `root` is a mount, with its anchor in the target. -/
inductive Kind where
  | el (n e : Nat)
  | title (id : Nat) (t : List Part) (r : Option Rec)
  | block (b : Nat) (sel : Rd (List Nat)) (body : Nat → List Node) (deps : List (Nat × Nat))
  | branch (k : Nat)
  | comp (c : Nat)
  | seg (a : Nat)
  | root (a : Nat)

/-- An instance, with the instances in it, in tree order. It is a node of the effect tree. -/
inductive Inst where
  | mk (k : Kind) (cs : List Inst)

/-- The key of a branch. -/
def Inst.key : Inst → Nat
  | .mk (.branch k) _ => k
  | _ => 0

mutual
/-- The nodes of an instance in its parent node, in order: an element, or the content of a block and its anchor.
    The content of `svelte:head` is not there (svelte-head.client.insert). -/
def doms : Inst → List Nat
  | .mk k cs => match k with
    | .el n _ => [n]
    | .title .. => []
    | .block b .. => domsL cs ++ [b]
    | .branch _ | .comp _ => domsL cs
    | .seg _ | .root _ => []
/-- `doms` for a list. -/
def domsL : List Inst → List Nat
  | [] => []
  | c :: cs => doms c ++ domsL cs
end

/-- The numbers of an instance: of its nodes, of its effect, or of the component instance. -/
def Kind.ids : Kind → List Nat
  | .el n e => [n, e]
  | .title id .. => [id]
  | .block b .. => [b]
  | .branch _ => []
  | .comp c => [c]
  | .seg a => [a]
  | .root a => [a]

mutual
/-- All numbers in an instance, in tree order. -/
def ids : Inst → List Nat
  | .mk k cs => k.ids ++ idsL cs
/-- `ids` for a list. -/
def idsL : List Inst → List Nat
  | [] => []
  | c :: cs => ids c ++ idsL cs
end

/-- What is in a list of child nodes: a node that the program did not create (`host`), or the content of a box: an
    element, a `svelte:head` element or a mount. -/
inductive Slot where
  | host (n : Nat)
  | el (n : Nat)
  | seg (a : Nat)
  | root (a : Nat)
  deriving DecidableEq, Repr

/-- The box of an instance with its content, for the instances that have one. -/
def Kind.box (ds : List Nat) : Kind → List (Slot × List Nat)
  | .el n e => [(.el n, ds ++ [e])]
  | .seg a => [(.seg a, ds ++ [a])]
  | .root a => [(.root a, ds ++ [a])]
  | _ => []

mutual
/-- The boxes in an instance with their contents, in tree order. -/
def boxes : Inst → List (Slot × List Nat)
  | .mk k cs => k.box (domsL cs) ++ boxesL cs
/-- `boxes` for a list. -/
def boxesL : List Inst → List (Slot × List Nat)
  | [] => []
  | c :: cs => boxes c ++ boxesL cs
end

/-- The content of `document.head` that a box is. -/
def segNodes : Slot × List Nat → List Nat
  | (.seg _, l) => l
  | _ => []

/-- The nodes that instances have in `document.head` as content of their `svelte:head` elements, in the order of
    the elements. -/
def headNodes (is : List Inst) : List Nat := (boxesL is).flatMap segNodes

/-- The slot of a `svelte:head` element. -/
def segSlot : Slot × List Nat → Option Slot
  | (.seg a, _) => some (.seg a)
  | _ => none

/-- The slots of the `svelte:head` elements of instances. -/
def segSlots (is : List Inst) : List Slot := (boxesL is).filterMap segSlot

/-! ## The document -/

/-- The nodes: `kids p` are the child nodes of the node `p` (0 is `document.head`, 1 the target), `lab` identifies the
    elements among them (none for an anchor), and the numbers from `next` are free. `hist` is instrumentation: what has been put into
    `document.head` and into the target, in the order in which it was; the functions only add to it. -/
structure Dom where
  next : Nat
  kids : Nat → List Nat
  lab : Nat → Option String
  hist : Nat → List Slot

/-- Inserts the nodes `ns` before the node `a`, which is at most once in a list. -/
def before (a : Nat) (ns l : List Nat) : List Nat := l.flatMap fun x => if x = a then ns ++ [x] else [x]

/-- Removes the nodes `X`. -/
def without (X l : List Nat) : List Nat := l.flatMap fun x => if x ∈ X then [] else [x]

/-- A new node before the node `a` (`a.before(n)`). -/
def Dom.insertNew (D : Dom) (a : Nat) (lab : Option String) : Dom :=
  { D with
    next := D.next + 1
    kids := fun q => before a [D.next] (D.kids q)
    lab := fun n => if n = D.next then lab else D.lab n }

/-- A new element before the node `a`, whose child nodes are one anchor. -/
def Dom.insertEl (D : Dom) (a : Nat) (lab : String) : Dom :=
  { D with
    next := D.next + 2
    kids := fun q => if q = D.next then [D.next + 1] else before a [D.next] (D.kids q)
    lab := fun n => if n = D.next then some lab else if n = D.next + 1 then none else D.lab n }

/-- A new node after the child nodes of `p` (0 or 1), for the slot `s` (sec-instantiatehead step 2). -/
def Dom.append (D : Dom) (p : Nat) (s : Nat → Slot) (lab : Option String) : Dom :=
  { next := D.next + 1
    kids := fun q => if q = p then D.kids q ++ [D.next] else D.kids q
    lab := fun n => if n = D.next then lab else D.lab n
    hist := fun q => if q = p then D.hist q ++ [s D.next] else D.hist q }

/-- Inserts existing nodes, which are not in the document, before the node `a`. -/
def Dom.insert (D : Dom) (a : Nat) (ns : List Nat) : Dom := { D with kids := fun q => before a ns (D.kids q) }

/-- Removes nodes from their parents. -/
def Dom.remove (D : Dom) (X : List Nat) : Dom := { D with kids := fun q => without X (D.kids q) }

/-! ## Instantiation -/

/-- The title elements of a fragment (sec-instantiatetitleelement): each gets an effect, which has not run. -/
def mkTitles : List Node → Dom → List Inst × Dom
  | [], D => ([], D)
  | .title t :: ns, D =>
    let r := mkTitles ns { D with next := D.next + 1 }
    (.mk (.title D.next t none) [] :: r.1, r.2)
  | _ :: ns, D => mkTitles ns D

/-- A fragment (sec-instantiatefragment) whose nodes `f` instantiates: its title elements come after its other
    nodes. -/
def frag (f : Dom → List Inst × Dom) (ns : List Node) (D : Dom) : List Inst × Dom :=
  let r := f D
  let s := mkTitles ns r.2
  (r.1 ++ s.1, s.2)

/-- Creates a branch for each key, in order. -/
def mkKeys (f : Nat → Dom → List Inst × Dom) : List Nat → Dom → List Inst × Dom
  | [], D => ([], D)
  | k :: ks, D =>
    let r := f k D
    let s := mkKeys f ks r.2
    (.mk (.branch k) r.1 :: s.1, s.2)

/-- The keys that the expression of a block gives. A key is at most once in an each block (each_key_duplicate). -/
def keysOf (E : Env) (sel : Rd (List Nat)) : List Nat := (sel.eval E.vals).eraseDups

/-- The dependencies of a block effect. -/
def selDeps (E : Env) (sel : Rd (List Nat)) : List (Nat × Nat) := stampR E (sel.reads E.vals)

mutual
/-- Instantiates a node that is not a title element or a `svelte:head` element, before the node `a`
    (sec-instantiatefragment step 2). A component instantiates its `svelte:head` first
    (sec-svelte-head-order). -/
def mkN (E : Env) (a : Nat) : Node → Dom → List Inst × Dom
  | .el lab cs, D =>
    let r := mkL E (D.next + 1) cs (D.insertEl a lab)
    ([.mk (.el D.next (D.next + 1)) r.1], r.2)
  | .title _, D => ([], D)
  | .block sel body, D =>
    let r := mkKeys (fun k => frag (mkL E D.next (body k)) (body k)) (keysOf E sel) (D.insertNew a none)
    ([.mk (.block D.next sel body (selDeps E sel)) r.1], r.2)
  | .comp body, D =>
    let r := mkHeads E body { D with next := D.next + 1 }
    let s := mkL E a body r.2
    ([.mk (.comp D.next) (r.1 ++ s.1)], s.2)
  | .head _, D => ([], D)
/-- `mkN` for the nodes of a list, in order. -/
def mkL (E : Env) (a : Nat) : List Node → Dom → List Inst × Dom
  | [], D => ([], D)
  | n :: ns, D =>
    let r := mkN E a n D
    let s := mkL E a ns r.2
    (r.1 ++ s.1, s.2)
/-- InstantiateHead (sec-instantiatehead) for the `svelte:head` elements of a template. -/
def mkHeads (E : Env) : List Node → Dom → List Inst × Dom
  | [], D => ([], D)
  | .head content :: ns, D =>
    let r := frag (mkL E D.next content) content (D.append 0 .seg none)
    let s := mkHeads E ns r.2
    (.mk (.seg D.next) r.1 :: s.1, s.2)
  | _ :: ns, D => mkHeads E ns D
end

/-- InstantiateFragment (sec-instantiatefragment) for the content of a branch or of `svelte:head`, before the
    node `a`. -/
def mkFrag (E : Env) (a : Nat) (ns : List Node) : Dom → List Inst × Dom := frag (mkL E a ns) ns

/-! ## Block effects -/

/-- Puts the branches for the keys, in order, before the anchor `b`: the branch of `cs` that has the key, with
    its nodes, or a new one. The branches of `cs` are not in the document. -/
def place (E : Env) (b : Nat) (body : Nat → List Node) (cs : List Inst) : List Nat → Dom → List Inst × Dom
  | [], D => ([], D)
  | k :: ks, D => match cs.find? (fun c => c.key = k) with
    | some c =>
      let s := place E b body cs ks (D.insert b (doms c))
      (c :: s.1, s.2)
    | none =>
      let r := mkFrag E b (body k) D
      let s := place E b body cs ks r.2
      (.mk (.branch k) r.1 :: s.1, s.2)

/-- The branches whose key is not in `ks`. -/
def deadOf (cs : List Inst) (ks : List Nat) : List Inst := cs.filter fun c => !decide (c.key ∈ ks)

/-- A run of the effect of a block with the anchor `b` and the branches `cs`: the branches whose key is gone are
    destroyed (sec-destroyeffect: their nodes and those of their `svelte:head` elements are removed), and the
    others are in the order of the keys. (The branches that stay are taken out and put back, which leaves the same nodes
    at the same places as fewer moves would.) -/
def runBlock (E : Env) (b : Nat) (sel : Rd (List Nat)) (body : Nat → List Node) (cs : List Inst) (D : Dom) :
    List Inst × Dom :=
  let ks := keysOf E sel
  place E b body cs ks (D.remove (domsL cs ++ headNodes (deadOf cs ks)))

mutual
/-- The title elements in an instance, in tree order, with their numbers, their contents and the records of the last runs
    of their effects. -/
def titles : Inst → List (Nat × List Part × Option Rec)
  | .mk k cs => match k with
    | .title id t rc => (id, t, rc) :: titlesL cs
    | _ => titlesL cs
/-- `titles` for a list. -/
def titlesL : List Inst → List (Nat × List Part × Option Rec)
  | [] => []
  | c :: cs => titles c ++ titlesL cs
end

/-- The title elements in instances whose effects have to run, in tree order. -/
def dueL (E : Env) (is : List Inst) : List Nat :=
  ((titlesL is).filter fun x => needsRun E x.2.1 x.2.2).map (·.1)

mutual
/-- Runs the first block effect in tree order that has to run (sec-traverseeffecttree), if there is one. The last
    result is what the traversal collects up to that point: the title elements that have to run and that come before the block, and
    those that the run instantiates. -/
def stepN (E : Env) : Inst → Dom → Option (Inst × Dom × List Nat)
  | .mk k cs, D =>
    let down := (stepL E cs D).map fun r => (Inst.mk k r.1, r.2)
    match k with
    | .block b sel body deps =>
      if dirtyD E deps then
        let r := runBlock E b sel body cs D
        some (.mk (.block b sel body (selDeps E sel)) r.1, r.2, (dueL E r.1).filter fun id => D.next ≤ id)
      else down
    | _ => down
/-- `stepN` for a list. -/
def stepL (E : Env) : List Inst → Dom → Option (List Inst × Dom × List Nat)
  | [], _ => none
  | c :: cs, D => match stepN E c D with
    | some r => some (r.1 :: cs, r.2)
    | none => (stepL E cs D).map fun r => (c :: r.1, r.2.1, dueL E [c] ++ r.2.2)
end

/-- Whether an instance is a block whose effect has to run. -/
def Kind.stale (E : Env) : Kind → Nat
  | .block _ _ _ deps => if dirtyD E deps then 1 else 0
  | _ => 0

mutual
/-- The number of block effects that have to run. -/
def stale (E : Env) : Inst → Nat
  | .mk k cs => k.stale E + staleL E cs
/-- `stale` for a list. -/
def staleL (E : Env) : List Inst → Nat
  | [] => 0
  | c :: cs => stale E c + staleL E cs
end

/-- Appends the numbers that are not there yet (sec-traverseeffecttree step 2.d). -/
def collect (q xs : List Nat) : List Nat := q ++ xs.filter fun x => !decide (x ∈ q)

/-- The traversal: runs block effects, at most `n`, and collects title elements after `q`. -/
def loopB (E : Env) : Nat → List Inst → Dom → List Nat → List Inst × Dom × List Nat
  | 0, is, D, q => (is, D, collect q (dueL E is))
  | n + 1, is, D, q => match stepL E is D with
    | some r => loopB E n r.1 r.2.1 (collect q r.2.2)
    | none => (is, D, collect q (dueL E is))

/-! ## Title effects -/

/-- The document. `title` is `document.title`, `hasTitle` whether there is a `title` element in the document, and
    `log` the assignments of the effects of title elements, each with the number of its element
    (instrumentation). -/
structure Doc where
  dom : Dom
  title : String
  hasTitle : Bool
  log : List (Nat × String)

/-- `document.title = s` (HTML, the title attribute of a Document): without a `title` element, one is appended to
    `document.head`. The text is not normalized. -/
def Doc.setTitle (P : Doc) (s : String) : Doc :=
  { P with
    title := s
    hasTitle := true
    dom := if P.hasTitle then P.dom else P.dom.append 0 .host (some "title") }

/-- The effect of the title element `id` (sec-instantiatetitleelement) assigns `s`. -/
def Doc.assign (P : Doc) (id : Nat) (s : String) : Doc :=
  { P.setTitle s with log := P.log ++ [(id, s)] }

/-- The runs of the effects of the title elements `ids`, in this order: each with the title text that it computes. -/
def runsOf (E : Env) (is : List Inst) (ids : List Nat) : List (Nat × String) :=
  ids.filterMap fun id => ((titlesL is).find? fun x => x.1 = id).map fun x => (id, titleText E.vals x.2.1)

mutual
/-- Records the runs of the effects of all title elements that have to run (sec-commitdependencies). -/
def markN (E : Env) : Inst → Inst
  | .mk k cs => .mk (match k with
    | .title id t rc => .title id t (if needsRun E t rc then some (record E t) else rc)
    | k => k) (markL E cs)
/-- `markN` for a list. -/
def markL (E : Env) : List Inst → List Inst
  | [] => []
  | c :: cs => markN E c :: markL E cs
end

/-! ## Server output -/

/-- What a template gives, without instances: the labels of the elements at its position, those of the content of its
    `svelte:head` elements, in the order of these elements, and the title texts, in the order in which server rendering
    renders the title elements (sec-svelte-head-title-server). -/
structure Out where
  here : List String := []
  head : List String := []
  titles : List String := []
  deriving DecidableEq, Repr

/-- One output after another. -/
def Out.add (a b : Out) : Out := ⟨a.here ++ b.here, a.head ++ b.head, a.titles ++ b.titles⟩

/-- The title texts of the title elements of a fragment. -/
def ownTitles (vals : Nat → Val) (ns : List Node) : List String :=
  ns.filterMap fun
    | .title t => some (titleText vals t)
    | _ => none

/-- The output for each key, in order. -/
def outKeys (f : Nat → Out) : List Nat → Out
  | [] => {}
  | k :: ks => (f k).add (outKeys f ks)

mutual
/-- The output of a node that is not a title element or a `svelte:head` element (sec-ssr-construct-output). -/
def outN (E : Env) : Node → Out
  | .el lab cs => { outL E cs with here := [lab] }
  | .title _ => {}
  | .block sel body =>
    outKeys (fun k => (outL E (body k)).add { titles := ownTitles E.vals (body k) }) (keysOf E sel)
  | .comp body => (outHeads E body).add (outL E body)
  | .head _ => {}
/-- `outN` for a list. -/
def outL (E : Env) : List Node → Out
  | [] => {}
  | n :: ns => (outN E n).add (outL E ns)
/-- The output of the `svelte:head` elements of a template: their content is head content. -/
def outHeads (E : Env) : List Node → Out
  | [] => {}
  | .head content :: ns =>
    let o := (outL E content).add { titles := ownTitles E.vals content }
    ({ head := o.here ++ o.head, titles := o.titles } : Out).add (outHeads E ns)
  | _ :: ns => outHeads E ns
end

/-- The title that server rendering outputs for a template (svelte-head.title.server): the one rendered last. -/
def serverTitle (E : Env) (n : Node) : Option String := (outN E n).titles.getLast?

/-! ## The page -/

/-- The page with the mounted component instances, in the order in which a flush traverses their effect trees. -/
structure World where
  env : Env
  roots : List Inst
  doc : Doc

/-- The page with nothing mounted. Its target is empty; `document.head` has no node, and no `title` element. -/
def World.init (vals : Nat → Val) : World :=
  ⟨⟨vals, fun _ => 0⟩, [], ⟨⟨2, fun _ => [], fun _ => none, fun _ => []⟩, "", false, []⟩⟩

/-- `mount` (sec-mount) of a component with the template `body`: an anchor in the target, and the instance before it.
    With `hyd`, it is `hydrate` of a page into which the server output of the component has been inserted: the
    instance has the nodes of the server (svelte-head.hydrate), so the page is the same, but the `title` element of the server output is
    there. -/
def World.mount (W : World) (hyd : Bool) (body : List Node) : World :=
  let D := W.doc.dom
  let r := mkN W.env D.next (.comp body) (D.append 1 .root none)
  let P := { W.doc with dom := r.2 }
  { W with
    roots := W.roots ++ [.mk (.root D.next) r.1]
    doc := match hyd, serverTitle W.env (.comp body) with
      | true, some s => if P.hasTitle then P else P.setTitle s
      | _, _ => P }

/-- Whether an instance is the mount with the anchor `a`. -/
def Inst.isRoot (a : Nat) : Inst → Bool
  | .mk (.root b) _ => b == a
  | _ => false

/-- `unmount` (sec-unmount) of the mount with the anchor `a`: its effects are destroyed (sec-destroyeffect), so its
    nodes and those of its `svelte:head` elements are removed. -/
def World.unmount (W : World) (a : Nat) : World :=
  let dead := W.roots.filter (·.isRoot a)
  { W with
    roots := W.roots.filter fun i => !i.isRoot a
    doc := { W.doc with dom := W.doc.dom.remove ((boxesL dead).flatMap (·.2)) } }

/-- `flushSync` (sec-flushsync). -/
def World.flush (W : World) : World :=
  let r := loopB W.env (staleL W.env W.roots) W.roots W.doc.dom []
  { W with
    roots := markL W.env r.1
    doc := (runsOf W.env r.1 r.2.2).foldl (fun P x => P.assign x.1 x.2) { W.doc with dom := r.2.1 } }

/-- An operation: an assignment to a variable, a mount or a hydration, the destruction of a mount, a flush, or the insertion
    of an element into `document.head` by another program, as the first or as the last child. `last a`: the effect tree of the
    mount with the anchor `a` is from now on traversed after the others. In which order a flush traverses the effect trees is
    implementation-defined (sec-resolveroots, Annex E); with `last` between the other operations, every order is possible in every flush. -/
inductive Op where
  | set (x : Nat) (v : Val)
  | mount (hyd : Bool) (body : List Node)
  | unmount (a : Nat)
  | flush
  | host (first : Bool) (lab : String)
  | last (a : Nat)

/-- A node that another program inserts as the first child of `document.head`. -/
def Dom.prepend (D : Dom) (lab : String) : Dom :=
  { next := D.next + 1
    kids := fun q => if q = 0 then D.next :: D.kids q else D.kids q
    lab := fun n => if n = D.next then some lab else D.lab n
    hist := fun q => if q = 0 then .host D.next :: D.hist q else D.hist q }

/-- Performs an operation. -/
def step (W : World) : Op → World
  | .set x v => { W with env := W.env.set x v }
  | .mount hyd body => W.mount hyd body
  | .unmount a => W.unmount a
  | .flush => W.flush
  | .host first lab =>
    { W with doc := { W.doc with dom := if first then W.doc.dom.prepend lab else W.doc.dom.append 0 .host (some lab) } }
  | .last a => { W with roots := W.roots.filter (fun i => !i.isRoot a) ++ W.roots.filter (·.isRoot a) }

/-- Performs operations. -/
def steps (W : World) (os : List Op) : World := os.foldl step W

/-- The states that operations produce. -/
inductive Reach : World → Prop where
  | init (vals : Nat → Val) : Reach (World.init vals)
  | step {W : World} (h : Reach W) (o : Op) : Reach (step W o)

/-- The labels of nodes; an anchor has none. -/
def Dom.labels (D : Dom) (l : List Nat) : List String := l.filterMap D.lab

end SvelteRender.Pkg16SpecialElements06
