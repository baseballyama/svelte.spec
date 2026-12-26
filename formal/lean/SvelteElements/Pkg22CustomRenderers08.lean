/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": crossings that share a container
  (sec-shared-containers).

  * `syncBox` is SyncSharedContainer for one container: it reads the host tree (`path`, `ltPath`), sorts the
    crossings of each host tree (`isort`), puts them into the places that the crossings of this tree had (`fill`),
    and moves the contents with `insert` of the guest (`arrange`). `settle` repeats it for all containers until
    nothing moves (renderer.cross.shared-container-nested).
  * `mk`, `upd` and `kill` render, update and destroy content that crosses renderers, like the functions of
    package 07, but a renderer can answer with a container that other crossings use (`Ans.box`).
  * `run` is a mounted component: a mount queues a microtask that synchronizes the containers, and an update
    synchronizes them before its user effects run (renderer.cross.shared-container).

  The nodes of all renderers are in one store, with one numbering: a node belongs to the renderer that created it, and
  the containers are not children of the nodes of their crossings. Which renderer an operation is performed with is the
  subject of package 07.
-/
import SvelteElements.Pkg22CustomRenderers07Reqs

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-- The store of the nodes. -/
abbrev S := Store Nat Unit

/-- The children of a node (`getFirstChild`, `getNextSibling`, sec-renderer-objects). -/
def kidsOf (s : S) (n : Nat) : List Nat := ((s n).map (·.children)).getD []

/-- The parent of a node (`getParent`, sec-renderer-objects). -/
def parOf (s : S) (n : Nat) : Option Nat := (s n).bind (·.parent)

/-- A crossing that is registered with a container (sec-crossrenderers step 10): the host and the guest, the node in the
    host tree, the container, and the markers around the content. -/
structure Cr where
  host : Rd
  guest : Rd
  node : Nat
  box : Nat
  start : Nat
  stop : Nat
deriving DecidableEq, Repr

/-- The state of a run: the nodes; the next new node; the crossings registered with each container, in the order of their
    contents; the containers that had a crossing; and the number of calls of `embed` and `host`. -/
structure World where
  st : S
  next : Nat
  reg : Nat → List Cr
  boxes : List Nat
  calls : Nat

/-- The records of a store in a table (for the executable: it is computed when a world is built, not when the store is read). -/
def tbl (k : Nat) (s : S) : Array (Option (Rec Nat Unit)) := Array.ofFn (n := k) fun i => s i.val

/-- A store that is read from a table. -/
def look (t : Array (Option (Rec Nat Unit))) (s : S) : S := fun n => if h : n < t.size then t[n] else s n

/-- A store with its records in a table is the same function. -/
theorem tab_eq (k : Nat) (s : S) : look (tbl k s) s = s := by
  funext n; unfold look tbl; split <;> simp

/-! ## SyncSharedContainer -/

/-- The node and its ancestors, the root of its tree first (sec-syncsharedcontainer step 3). `fuel` bounds their number. -/
def path (s : S) : Nat → Nat → List Nat
  | 0, n => [n]
  | f + 1, n => match parOf s n with
    | some p => path s f p ++ [n]
    | none => [n]

/-- Tree order of two nodes of one tree, given their paths, below the siblings `K`: the first two different nodes on the
    paths are siblings, and their order decides (sec-syncsharedcontainer step 4). -/
def ltPath (s : S) : List Nat → List Nat → List Nat → Bool
  | K, x :: xs, y :: ys => if x = y then ltPath s (kidsOf s x) xs ys else decide (K.idxOf x < K.idxOf y)
  | _, _, _ => false

/-- The path of the host node of a crossing. -/
def World.path (w : World) (c : Cr) : List Nat := Pkg22CustomRenderers08.path w.st w.next c.node

/-- The root of the host tree that has the host node of a crossing (sec-syncsharedcontainer step 3). -/
def World.root (w : World) (c : Cr) : Nat := (w.path c).headD c.node

/-- Whether the host node of `c` is before that of `d` in their tree. -/
def World.lt (w : World) (c d : Cr) : Bool := ltPath w.st [] (w.path c) (w.path d)

/-- Insertion into a sorted list, after the elements that are not greater. -/
def ins (lt : Cr → Cr → Bool) (x : Cr) : List Cr → List Cr
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: ins lt x ys

/-- Sorting by insertion. -/
def isort (lt : Cr → Cr → Bool) : List Cr → List Cr
  | [] => []
  | x :: xs => ins lt x (isort lt xs)

/-- Step 5 of SyncSharedContainer (sec-syncsharedcontainer): each place of `cs` gets the next crossing of the group of
    the crossing that is there. `G` are the groups that are left. -/
def fill (key : Cr → Nat) : List Cr → (Nat → List Cr) → List Cr
  | [], _ => []
  | c :: cs, G => match G (key c) with
    | [] => c :: fill key cs G
    | d :: ds => d :: fill key cs (fun τ => if τ = key c then ds else G τ)

/-- The order of the crossings of a container that follows their host nodes (sec-syncsharedcontainer steps 3 to 5). -/
def World.order (w : World) (cs : List Cr) : List Cr :=
  fill w.root cs fun τ => isort w.lt (cs.filter fun c => decide (w.root c = τ))

/-- Whether all crossings have the same host (sec-syncsharedcontainer step 2). -/
def uniform : List Cr → Bool
  | [] => true
  | c :: cs => cs.all fun d => decide (d.host = c.host)

/-- The nodes between the markers of a crossing, among the children of its container. -/
def content (K : List Nat) (c : Cr) : List Nat :=
  ((K.dropWhile (fun n => decide (n ≠ c.start))).drop 1).takeWhile fun n => decide (n ≠ c.stop)

/-- The nodes of a crossing in its container: its start marker, its content and its end marker. -/
def block (K : List Nat) (c : Cr) : List Nat := c.start :: (content K c ++ [c.stop])

/-- Move nodes, one after the other, before the child `a` of `b` with `insert`. -/
def moveAll (s : S) (b a : Nat) (X : List Nat) : S := X.foldl (fun s x => s.insert b x (some a)) s

/-- Step 6 of SyncSharedContainer (sec-syncsharedcontainer): from the second to last crossing backwards, the content of a
    crossing that is not immediately before that of the next one is moved there. -/
def arrange (s : S) (b : Nat) : List Cr → S
  | [] => s
  | c :: cs =>
    let s := arrange s b cs
    match cs with
    | [] => s
    | d :: _ => if s.nextSibling c.stop = some d.start then s else moveAll s b d.start (block (kidsOf s b) c)

/-- A store and the number of its nodes (for the executable: `arrangeT` is `arrange` with a table after every move). -/
structure Put where
  s : S
  k : Nat

def Put.ins (q : Put) (b a x : Nat) : Put := ⟨look (tbl q.k (q.s.insert b x (some a))) (q.s.insert b x (some a)), q.k⟩

def arrangeT (q : Put) (b : Nat) : List Cr → Put
  | [] => q
  | c :: cs =>
    let q := arrangeT q b cs
    match cs with
    | [] => q
    | d :: _ => if q.s.nextSibling c.stop = some d.start then q else (block (kidsOf q.s b) c).foldl (fun q x => q.ins b d.start x) q

theorem insT_eq (b a : Nat) : ∀ (X : List Nat) (q : Put), (X.foldl (fun q x => q.ins b a x) q).s = moveAll q.s b a X
  | [], _ => rfl
  | x :: X, q => by
    rw [List.foldl_cons, insT_eq b a X]
    unfold Put.ins; dsimp only; rw [tab_eq]; rfl

theorem arrangeT_eq (q : Put) (b : Nat) : ∀ cs : List Cr, (arrangeT q b cs).s = arrange q.s b cs
  | [] => rfl
  | [_] => rfl
  | c :: d :: cs => by
    have ih := arrangeT_eq q b (d :: cs)
    unfold arrangeT arrange
    dsimp only
    rw [← ih]
    split
    · rfl
    · exact insT_eq _ _ _ _

/-- **SyncSharedContainer** (sec-syncsharedcontainer) for the container `b`, and whether content moved. -/
def syncBox (w : World) (b : Nat) : World × Bool :=
  if uniform (w.reg b) then
    let o := w.order (w.reg b)
    if o = w.reg b then (w, false)
    else ({ w with st := (arrangeT ⟨w.st, w.next⟩ b o).s, reg := fun b' => if b' = b then o else w.reg b' }, true)
  else (w, false)

/-- SyncSharedContainer for each of the containers `bs`. -/
def pass : List Nat → World → World × Bool
  | [], w => (w, false)
  | b :: bs, w =>
    let r := syncBox w b
    let q := pass bs r.1
    (q.1, r.2 || q.2)

/-- **All shared containers are synchronized until no content moves** (renderer.cross.shared-container-nested), with at most
    `fuel` rounds; `none` when content still moves in the last one. -/
def settle : Nat → World → Option World
  | 0, _ => none
  | f + 1, w =>
    let r := pass w.boxes w
    if r.2 then settle f r.1 else some r.1

/-! ## Templates and instances -/

/-- A template: nothing; two parts; an expression tag; an element; the content of a component that belongs to the
    renderer `g`; an if block; a keyed each block. The expressions are functions of the scope. -/
inductive Tm (E : Type) where
  | nil
  | seq (a b : Tm E)
  | text (e : E → String)
  | elem (name : String) (k : Tm E)
  | place (g : Rd) (k : Tm E)
  | cond (c : E → Bool) (x y : Tm E)
  | each (items : E → List (String × E)) (k : Tm E)

/-- A connection (sec-renderer-crossings): the kind of its `node`, if it has one, and its `container`: one that exists,
    which other crossings can use too, or a new one. -/
structure Ans where
  node : Option NewKind
  box : Option Nat

/-- What the renderers answer to the calls of `embed` and `host`: for the number of the call, the guest and the container of the
    crossing around the position, if there is one. -/
abbrev Answers := Nat → Rd → Option Nat → Ans

/-- Rendered content, as in package 07. -/
inductive Inst (E : Type) where
  | nil
  | seq (a b : Inst E)
  | text (n : Nat) (e : E → String)
  | elem (n m : Nat) (name : String) (k : Inst E)
  | here (k : Inst E)
  | cross (c : Cr) (k : Inst E)
  | cond (m : Nat) (b : Bool) (c : E → Bool) (x y : Tm E) (k : Inst E)
  | each (m : Nat) (items : E → List (String × E)) (t : Tm E) (its : Inst E)
  | item (key : String) (a rest : Inst E)

/-! ## The operations of the runtime -/

/-- Create a node: the node `w.next`. -/
def World.new (w : World) (k : NewKind) : World := { w with st := look (tbl (w.next + 1) (w.st.alloc w.next k.kind)) (w.st.alloc w.next k.kind), next := w.next + 1 }

/-- Insert the node `x` before `a`: a node that is in a tree is moved. -/
def World.bef (w : World) (a x : Nat) : World := match parOf w.st a with
  | some p => { w with st := look (tbl w.next (w.st.insert p x (some a))) (w.st.insert p x (some a)) }
  | none => w

/-- Insert the node `x` at the end of `p`. -/
def World.app (w : World) (p x : Nat) : World := { w with st := look (tbl w.next (w.st.insert p x none)) (w.st.insert p x none) }

/-- Remove nodes. -/
def World.drop (w : World) (X : List Nat) : World := X.foldl (fun w x => { w with st := look (tbl w.next (w.st.remove x)) (w.st.remove x) }) w

/-- `setText`. -/
def World.setText (w : World) (n : Nat) (t : String) : World := { w with st := look (tbl w.next (w.st.setText n t)) (w.st.setText n t) }

/-- Create a node and insert it before `a`. -/
def World.add (w : World) (k : NewKind) (a : Nat) : World := (w.new k).bef a w.next

/-- The marker of a block. -/
def cm : NewKind := .comment ""

/-- Register a crossing with its container (sec-crossrenderers step 10). -/
def World.register (w : World) (c : Cr) : World :=
  { w with reg := fun b => if b = c.box then w.reg b ++ [c] else w.reg b,
           boxes := if c.box ∈ w.boxes then w.boxes else w.boxes ++ [c.box] }

/-- Unregister a crossing (sec-crossrenderers step 14.a). -/
def World.unregister (w : World) (c : Cr) : World :=
  { w with reg := fun b => if b = c.box then (w.reg b).erase c else w.reg b }

/-- The container of a connection: the one that the renderer named, or a new fragment. -/
def World.box (w : World) (ans : Ans) : Nat × World := match ans.box with
  | some b => (b, w)
  | none => (w.next, w.new .fragment)

/-- Steps 6 to 10 of CrossRenderers (sec-crossrenderers): the node of the connection, or a marker of the host, is inserted
    before `a`, two markers are appended to the container, and the crossing is registered. -/
def World.cross (w : World) (r g : Rd) (ans : Ans) (a : Nat) : World × Cr :=
  let q := ({ w.add (ans.node.getD (markerKind r)) a with calls := w.calls + 1 } : World).box ans
  let c : Cr := ⟨r, g, w.next, q.1, q.2.next, q.2.next + 1⟩
  ((((q.2.new (markerKind g)).app q.1 c.start).new (markerKind g)).app q.1 c.stop |>.register c, c)

section
variable {E : Type}

/-- The nodes of an instance that are children of the node that it is rendered in, in order. -/
def tops : Inst E → List Nat
  | .nil => []
  | .seq a b => tops a ++ tops b
  | .text n _ => [n]
  | .elem n _ _ _ => [n]
  | .here k => tops k
  | .cross c _ => [c.node]
  | .cond m _ _ _ _ k => tops k ++ [m]
  | .each m _ _ its => tops its ++ [m]
  | .item _ a rest => tops a ++ tops rest

/-- The teardown of an instance whose nodes are already removed (sec-crossrenderers step 14). -/
def fin : Inst E → World → World
  | .seq a b, w => fin b (fin a w)
  | .elem _ _ _ k, w => fin k w
  | .here k, w => fin k w
  | .cross c k, w => ((fin k w).unregister c).drop (c.start :: (tops k ++ [c.stop]))
  | .cond _ _ _ _ _ k, w => fin k w
  | .each _ _ _ its, w => fin its w
  | .item _ a rest, w => fin rest (fin a w)
  | _, w => w

/-- Destroy an instance: its nodes are removed, then it is torn down. -/
def kill (i : Inst E) (w : World) : World := fin i (w.drop (tops i))

/-- Take the item with a key out of a list. -/
def pull (key : String) : List (String × Inst E) → Option (Inst E × List (String × Inst E))
  | [] => none
  | (k, a) :: l => if k = key then some (a, l) else (pull key l).map fun x => (x.1, (k, a) :: x.2)

/-- The items of an each block as a list, and back. -/
def ofL : List (String × Inst E) → Inst E
  | [] => .nil
  | (k, a) :: l => .item k a (ofL l)

/-- Arrange the items of an each block before its marker `m` (sec-each-block): an item that exists is moved, another one is
    rendered by `go`. `rem` are the items that are not placed yet. -/
def arr (go : E → World → World × Inst E) (m : Nat) :
    List (String × E) → List (String × Inst E) → List (String × Inst E) → World → World × List (String × Inst E)
  | [], rem, done, w => (w, done ++ rem)
  | (key, σ) :: l, rem, done, w => match pull key rem with
    | some (a, rem) => arr go m l rem (done ++ [(key, a)]) ((tops a).foldl (fun w x => w.bef m x) w)
    | none => arr go m l rem (done ++ [(key, (go σ w).2)]) (go σ w).1

/-- **Render a template before the anchor `a`** where the renderer `r` is current, in the container `o` if a
    crossing is around it (sec-instantiatefragment, sec-crossrenderers). -/
def mk (P : Answers) : Tm E → Rd → Option Nat → E → Nat → World → World × Inst E
  | .nil, _, _, _, _, w => (w, .nil)
  | .seq x y, r, o, σ, a, w =>
    let p := mk P x r o σ a w
    let q := mk P y r o σ a p.1
    (q.1, .seq p.2 q.2)
  | .text e, _, _, σ, a, w => (w.add (.text (e σ)) a, .text w.next e)
  | .elem name k, r, o, σ, a, w =>
    let p := mk P k r o σ (w.next + 1) (((w.add (.element name) a).new cm).app w.next (w.next + 1))
    (p.1, .elem w.next (w.next + 1) name p.2)
  | .place g k, r, o, σ, a, w =>
    if g = r then
      let p := mk P k r o σ a w
      (p.1, .here p.2)
    else
      let q := w.cross r g (P w.calls g o) a
      let p := mk P k g (some q.2.box) σ q.2.stop q.1
      (p.1, .cross q.2 p.2)
  | .cond c x y, r, o, σ, a, w =>
    let p := if c σ then mk P x r o σ w.next (w.add cm a) else mk P y r o σ w.next (w.add cm a)
    (p.1, .cond w.next (c σ) c x y p.2)
  | .each items k, r, o, σ, a, w =>
    let p := arr (fun σ w' => mk P k r o σ w.next w') w.next (items σ) [] [] (w.add cm a)
    (p.1, .each w.next items k (ofL p.2))

mutual
/-- **Update an instance** to a new scope (sec-flush, sec-blocks). -/
def upd (P : Answers) : Inst E → Rd → Option Nat → E → World → World × Inst E
  | .nil, _, _, _, w => (w, .nil)
  | .seq a b, r, o, σ, w =>
    let p := upd P a r o σ w
    let q := upd P b r o σ p.1
    (q.1, .seq p.2 q.2)
  | .text n e, _, _, σ, w => (w.setText n (e σ), .text n e)
  | .elem n m name k, r, o, σ, w =>
    let p := upd P k r o σ w
    (p.1, .elem n m name p.2)
  | .here k, r, o, σ, w =>
    let p := upd P k r o σ w
    (p.1, .here p.2)
  | .cross c k, _, _, σ, w =>
    let p := upd P k c.guest (some c.box) σ w
    (p.1, .cross c p.2)
  | .cond m b c x y k, r, o, σ, w =>
    if c σ = b then
      let p := upd P k r o σ w
      (p.1, .cond m b c x y p.2)
    else
      let p := mk P (if c σ then x else y) r o σ m (kill k w)
      (p.1, .cond m (c σ) c x y p.2)
  | .each m items t its, r, o, σ, w =>
    let p := updIts P its r o (items σ) w
    let q := arr (fun σ w => mk P t r o σ m w) m (items σ) p.2 [] p.1
    (q.1, .each m items t (ofL q.2))
  | .item key a rest, _, _, _, w => (w, .item key a rest)

/-- Update the items of an each block that have a key in the new collection, and destroy the others. -/
def updIts (P : Answers) : Inst E → Rd → Option Nat → List (String × E) → World → World × List (String × Inst E)
  | .item key a rest, r, o, l, w => match l.lookup key with
    | none => updIts P rest r o l (kill a w)
    | some σ =>
      let p := upd P a r o σ w
      let q := updIts P rest r o l p.1
      (q.1, (key, p.2) :: q.2)
  | _, _, _, _, w => (w, [])
end

/-! ## A mounted component -/

/-- What can happen to a mounted component: its state changes and the change is flushed (sec-flush), or a microtask
    runs. -/
inductive Step (E : Type) where
  | flush (σ : E)
  | microtask

/-- A mounted component: the world, the content, whether a synchronization is queued as a microtask, and what the user
    effects of each flush saw, and code after each microtask. -/
structure Mounted (E : Type) where
  w : World
  i : Inst E
  queued : Bool
  seen : List World

/-- `mount` before the anchor `a`: the content is rendered, and a microtask is queued that synchronizes the
    containers (renderer.cross.shared-container: "no later than the next microtask after the crossings are created"). -/
def mount (P : Answers) (t : Tm E) (r : Rd) (σ : E) (a : Nat) (w : World) : Mounted E :=
  let p := mk P t r none σ a w
  ⟨p.1, p.2, true, []⟩

/-- One step: a flush updates the content and synchronizes the containers, and then the user effects run, which see
    the world at this time (renderer.cross.shared-container: "before the user effects of that update run"); a microtask
    performs the queued synchronization. `none`: the synchronization needs more than `fuel` rounds. -/
def Mounted.step (P : Answers) (r : Rd) (fuel : Nat) (m : Mounted E) : Step E → Option (Mounted E)
  | .flush σ =>
    let p := upd P m.i r none σ m.w
    (settle fuel p.1).map fun w => ⟨w, p.2, m.queued, m.seen ++ [w]⟩
  | .microtask =>
    if m.queued then (settle fuel m.w).map fun w => ⟨w, m.i, false, m.seen ++ [w]⟩
    else some { m with seen := m.seen ++ [m.w] }

/-- Some steps. -/
def Mounted.steps (P : Answers) (r : Rd) (fuel : Nat) : List (Step E) → Mounted E → Option (Mounted E)
  | [], m => some m
  | s :: l, m => (m.step P r fuel s).bind (Mounted.steps P r fuel l)

end

end SvelteElements.Pkg22CustomRenderers08
