/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": the life of content that several renderers
  own: insertion, updates, moves, errors and teardown (sec-custom-renderer-mount, sec-crossrenderers,
  sec-custom-renderer-constructs).

  A template (`Tm`) has texts, elements, components and snippets with a renderer, if blocks, keyed each
  blocks, `await` expressions and boundaries with `onerror`, `failed` and `pending`. The expressions are
  functions of the scope, of any type `E`: they can throw, and an `await` expression can have no value yet, so
  that a scope also says which promises are settled. An instance (`Inst`) is what the runtime keeps of rendered
  content: its nodes, the renderer of each crossing, and the code that updates it.

  The machine calls the renderers: `mk` renders a template before an anchor, `upd` updates an instance to
  a new scope, `kill` destroys it. There is one node store for each renderer (`Store` of `Store.lean`), and an
  operation of a renderer reads and changes its own store only. The log has the connections that `embed` and
  `host` return, the ends of the crossings, each with the stores at the time when `destroy` is called, and the calls
  of `onerror`.

  The model handles an exception at once, where the reference implementation does so later in the same flush.
-/
import SvelteElements.Pkg22CustomRenderers06Store

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

deriving instance DecidableEq for NewKind

/-- The node store of one renderer. Attributes play no role here, so their values are of type `Unit`. -/
abbrev S := Store Nat Unit

/-! ## Templates -/

/-- An exception: a runtime error with a code, or an exception of the program or of a renderer. -/
inductive Err where
  | code (c : String)
  | user (m : String)
deriving DecidableEq, Repr

/-- Which properties a boundary has (sec-svelte-boundary): `onerror`, `failed`, `pending`. -/
structure Props where
  on : Bool
  failed : Bool
  pending : Bool
deriving DecidableEq, Repr

/-- Whether a boundary is able to handle an exception (svelte-boundary.able). -/
def Props.able (h : Props) : Bool := h.on || h.failed

/-- A template: nothing; two parts, one after the other; an expression tag; an expression tag with an `await`
    expression, which has no value while its promise is pending; an element; the content of a component or a
    snippet that belongs to the renderer `g`, with the function that gives its scope, the props among it, from
    the scope around it; an if block; an each block, whose collection gives the keys and the scopes of the items;
    and a boundary, with the scope of its `failed` snippet for an exception, the `failed` and the `pending`
    snippet and the content. -/
inductive Tm (E : Type) where
  | nil
  | seq (a b : Tm E)
  | text (e : E → Except Err String)
  | wait (e : E → Option (Except Err String))
  | elem (name : String) (k : Tm E)
  | place (g : Rd) (props : E → E) (k : Tm E)
  | cond (c : E → Except Err Bool) (x y : Tm E)
  | each (items : E → Except Err (List (String × E))) (k : Tm E)
  | bnd (h : Props) (arg : Err → E → E) (f p k : Tm E)

/-! ## Crossings and worlds -/

/-- A connection as the renderer returns it (sec-renderer-crossings): the kind of its `node`, if it has one; its
    `container`, with the nodes that it already has; and whether it has a `destroy` function. -/
structure Conn where
  node : Option NewKind
  box : NewKind
  old : List NewKind
  destroy : Bool

/-- What the renderers answer to the calls of `embed` and `host`, by the number of the call: a connection or an
    exception. -/
abbrev Answers := Nat → Except String Conn

/-- A crossing (sec-crossrenderers): the host and the guest; the node in the host tree and its kind; the
    container, its kind and the nodes that it had before; the markers `start` and `stop` around the
    content in it; and whether the connection has a `destroy` function. -/
structure Cr where
  host : Rd
  guest : Rd
  node : Nat
  nodeKind : NewKind
  box : Nat
  boxKind : NewKind
  old : List Nat
  start : Nat
  stop : Nat
  destroy : Bool
deriving DecidableEq, Repr

/-- An entry of the log: a new crossing; the end of a crossing, with the stores of all renderers when its
    `destroy` function is called; a call of `onerror`. -/
inductive Ev where
  | opened (c : Cr)
  | gone (c : Cr) (st : Rd → S)
  | onerror (e : Err)

/-- The state of a run: the node store of each renderer, the next new node, the log, and the number of calls of
    `embed` and `host`. -/
structure World where
  st : Rd → S
  next : Nat
  log : List Ev
  calls : Nat

/-- An operation of the renderer `r`: it changes the store of this renderer only (`on_st`). The records are kept in
    a table, as in `Pkg22CustomRenderers06.World.on`. -/
def World.on (w : World) (r : Rd) (f : S → S) : World :=
  let s := f (w.st r)
  let t := Array.ofFn (n := w.next + 1) fun i => s i.val
  { w with st := Pkg22CustomRenderers06.look t r s w.st }

theorem on_st (w : World) (r : Rd) (f : S → S) : (w.on r f).st = fun q => if q = r then f (w.st r) else w.st q :=
  Pkg22CustomRenderers06.look_eq _ _ _ _

/-- Add an entry to the log. -/
def World.say (w : World) (e : Ev) : World := { w with log := w.log ++ [e] }

/-- Create a node with the renderer `r`; it is the node `w.next`. -/
def World.new (w : World) (r : Rd) (k : NewKind) : World := { w.on r (·.alloc w.next k.kind) with next := w.next + 1 }

/-- `getParent` of the renderer `r`. -/
def World.parent (w : World) (r : Rd) (a : Nat) : Nat := ((w.st r a).bind (·.parent)).getD 0

/-- Insert the node `c` before `a` with the renderer `r`: a node that is in a tree is moved. -/
def World.bef (w : World) (r : Rd) (a c : Nat) : World := w.on r (·.insert (w.parent r a) c (some a))

/-- Insert the node `c` at the end of `p` with the renderer `r`. -/
def World.app (w : World) (r : Rd) (p c : Nat) : World := w.on r (·.insert p c none)

/-- Insert nodes before `a`, one after the other. -/
def World.befs (w : World) (r : Rd) (a : Nat) (X : List Nat) : World := X.foldl (fun w x => w.bef r a x) w

/-- Insert nodes at the end of `p`, one after the other. -/
def World.apps (w : World) (r : Rd) (p : Nat) (X : List Nat) : World := X.foldl (fun w x => w.app r p x) w

/-- Remove nodes with the renderer `r`. -/
def World.drop (w : World) (r : Rd) (X : List Nat) : World := X.foldl (fun w x => w.on r (·.remove x)) w

/-- Create a node and insert it before `a`. -/
def World.add (w : World) (r : Rd) (k : NewKind) (a : Nat) : World := (w.new r k).bef r a w.next

/-- The marker of a block. -/
def cm : NewKind := .comment ""

/-- Create an element, the node `w.next`, with a marker in it, and insert it before `a`. -/
def World.openElem (w : World) (r : Rd) (name : String) (a : Nat) : World :=
  (((w.new r (.element name)).new r cm).app r w.next (w.next + 1)).bef r a w.next

/-- What the renderer does itself when it makes a connection: the container, the node `w.next`, with
    the nodes that it already has. -/
def World.give (w : World) (g : Rd) (box : NewKind) (old : List NewKind) : World :=
  { w.on g (fun s n =>
      if n = w.next then some ⟨box.kind, List.range' (w.next + 1) old.length, none⟩
      else if w.next < n ∧ n < w.next + 1 + old.length then
        some ⟨((old[n - w.next - 1]?).getD cm).kind, [], some w.next⟩
      else s n) with next := w.next + 1 + old.length }

/-- The crossing that content of `g` where `r` is current gets for the connection `c` in the world `w`. The node is
    that of the connection, or a marker of the host (renderer.cross.no-node). -/
def crOf (w : World) (r g : Rd) (c : Conn) : Cr where
  host := r
  guest := g
  node := w.next
  nodeKind := c.node.getD (markerKind r)
  box := w.next + 1
  boxKind := c.box
  old := List.range' (w.next + 2) c.old.length
  start := w.next + 2 + c.old.length
  stop := w.next + 3 + c.old.length
  destroy := c.destroy

/-- Append the two markers of a crossing to the container `b` with the guest renderer `g`
    (sec-crossrenderers step 10): the nodes `w.next` and `w.next + 1`. -/
def World.marks (w : World) (g : Rd) (b : Nat) : World :=
  (((w.new g (markerKind g)).new g (markerKind g)).app g b w.next).app g b (w.next + 1)

/-- Steps 3 to 11 of CrossRenderers (sec-crossrenderers) for the connection `c`: its node, or a marker, is inserted
    before `a` with the host renderer, and two markers are appended to the container with the guest. -/
def World.cross (w : World) (r g : Rd) (c : Conn) (a : Nat) : World :=
  let w := { w with calls := w.calls + 1, log := w.log ++ [Ev.opened (crOf w r g c)] }
  ((w.add r (c.node.getD (markerKind r)) a).give g c.box c.old).marks g (w.next + 1)

/-! ## Instances -/

/-- What a boundary shows: its content; its `failed` snippet for an exception; or its `pending` snippet,
    while the content is in the fragment `v`. -/
inductive Shown where
  | ok
  | failed (e : Err)
  | wait (v : Nat)
deriving DecidableEq, Repr

/-- Rendered content. The nodes come first: of a text; of an element with the marker at its end; the marker at
    the end of a block. `item` is an item of an each block with the items after it. A boundary has the
    content that it shows, or that waits in the fragment, and the rendered `pending` snippet. -/
inductive Inst (E : Type) where
  | nil
  | seq (a b : Inst E)
  | text (n : Nat) (s : String) (e : E → Except Err String)
  | wait (n : Nat) (s : String) (busy : Bool) (e : E → Option (Except Err String))
  | elem (n m : Nat) (name : String) (k : Inst E)
  | here (props : E → E) (k : Inst E)
  | cross (c : Cr) (props : E → E) (k : Inst E)
  | cond (m : Nat) (b : Bool) (c : E → Except Err Bool) (x y : Tm E) (k : Inst E)
  | each (m : Nat) (items : E → Except Err (List (String × E))) (t : Tm E) (its : Inst E)
  | item (key : String) (a rest : Inst E)
  | bnd (m : Nat) (h : Props) (arg : Err → E → E) (f p t : Tm E) (st : Shown) (k q : Inst E)

section
variable {E : Type}

/-- The nodes of an instance that are children of the node that it is rendered in, in order. A crossing is one
    node of the host (sec-crossrenderers step 7). -/
def tops : Inst E → List Nat
  | .nil => []
  | .seq a b => tops a ++ tops b
  | .text n _ _ => [n]
  | .wait n _ _ _ => [n]
  | .elem n _ _ _ => [n]
  | .here _ k => tops k
  | .cross c _ _ => [c.node]
  | .cond m _ _ _ _ k => tops k ++ [m]
  | .each m _ _ its => tops its ++ [m]
  | .item _ a rest => tops a ++ tops rest
  | .bnd m _ _ _ _ _ (.wait _) _ q => tops q ++ [m]
  | .bnd m _ _ _ _ _ _ k _ => tops k ++ [m]

/-- Whether a content waits for a promise, outside the inner boundaries with a `pending` snippet
    (async.pending.nearest). -/
def busy : Inst E → Bool
  | .seq a b => busy a || busy b
  | .wait _ _ b _ => b
  | .elem _ _ _ k => busy k
  | .here _ k => busy k
  | .cross _ _ k => busy k
  | .cond _ _ _ _ _ k => busy k
  | .each _ _ _ its => busy its
  | .item _ a rest => busy a || busy rest
  | .bnd _ h _ _ _ _ _ k _ => !h.pending && busy k
  | _ => false

/-- The items of an each block as a list, and back. -/
def ofL : List (String × Inst E) → Inst E
  | [] => .nil
  | (k, a) :: l => .item k a (ofL l)

def toL : Inst E → List (String × Inst E)
  | .item k a rest => (k, a) :: toL rest
  | _ => []

/-! ## Teardown -/

/-- The teardown of an instance whose nodes are already removed (sec-destroyeffect, sec-crossrenderers step 14). For a
    crossing: its content is torn down, then the start marker, the content and the end marker are removed from
    the container with the guest renderer, and then the crossing ends, which calls `destroy`. A crossing in this
    content ends before that, while its node is still in the container of the outer crossing, whose own node is
    removed. -/
def fin : Inst E → Rd → World → World
  | .seq a b, r, w => fin b r (fin a r w)
  | .elem _ _ _ k, r, w => fin k r w
  | .here _ k, r, w => fin k r w
  | .cross c _ k, _, w =>
    let w := (fin k c.guest w).drop c.guest (c.start :: (tops k ++ [c.stop]))
    w.say (.gone c w.st)
  | .cond _ _ _ _ _ k, r, w => fin k r w
  | .each _ _ _ its, r, w => fin its r w
  | .item _ a rest, r, w => fin rest r (fin a r w)
  | .bnd _ _ _ _ _ _ _ k q, r, w => fin q r (fin k r w)
  | _, _, w => w

/-- **Destroy an instance** of the renderer `r`: its nodes are removed with this renderer, then it is torn
    down. -/
def kill (i : Inst E) (r : Rd) (w : World) : World := fin i r (w.drop r (tops i))

/-! ## Rendering -/

/-- The result of rendering or updating: the world, the instance, also when it was not completed, and the exception. -/
structure Out (E : Type) where
  w : World
  i : Inst E
  err : Option Err

/-- The same for the items of an each block. -/
structure OutL (E : Type) where
  w : World
  l : List (String × Inst E)
  err : Option Err

/-- Take the item with a key out of a list. -/
def pull (key : String) : List (String × Inst E) → Option (Inst E × List (String × Inst E))
  | [] => none
  | (k, a) :: l => if k = key then some (a, l) else (pull key l).map fun x => (x.1, (k, a) :: x.2)

/-- Arrange the items of an each block before its marker `m` (sec-each-block): in the order of the collection, an item that
    exists is moved there, and another one is rendered there by `go`. `rem` are the items that are not
    placed yet, `done` the others. -/
def arr (go : E → World → Out E) (r : Rd) (m : Nat) :
    List (String × E) → List (String × Inst E) → List (String × Inst E) → World → OutL E
  | [], rem, done, w => ⟨w, rem ++ done, none⟩
  | (key, σ) :: l, rem, done, w => match pull key rem with
    | some (a, rem) => arr go r m l rem (done ++ [(key, a)]) (w.befs r m (tops a))
    | none =>
      let o := go σ w
      match o.err with
      | some e => ⟨o.w, rem ++ (done ++ [(key, o.i)]), some e⟩
      | none => arr go r m l rem (done ++ [(key, o.i)]) o.w

/-- What a boundary does with an exception of its content (sec-svelte-boundary, sec-boundaryfail): when it is able to
    handle one, the content and the `pending` snippet are destroyed, `onerror` is called, and the `failed` snippet, if
    there is one, is rendered by `go`; otherwise the exception goes on. -/
def caught (go : E → World → Out E) (r : Rd) (σ : E) (m : Nat) (h : Props) (arg : Err → E → E) (f p t : Tm E) (st : Shown)
    (k q : Inst E) (e : Err) (w : World) : Out E :=
  if h.able then
    let w := kill q r (kill k r w)
    let w := if h.on then w.say (.onerror e) else w
    if h.failed then
      let o := go (arg e σ) w
      ⟨o.w, .bnd m h arg f p t (.failed e) o.i .nil, o.err⟩
    else ⟨w, .bnd m h arg f p t (.failed e) .nil .nil, none⟩
  else ⟨w, .bnd m h arg f p t st k q, some e⟩

/-- The exception of an each block with two items of the same key (each.keyed.duplicate). -/
def dup : Err := .code "each_key_duplicate"

/-- **Render a template before the anchor `a`** in a tree of the renderer `r`, which is current
    (sec-instantiatefragment, sec-custom-renderer-component-instantiation, sec-crossrenderers). -/
def mk (P : Answers) : Tm E → Rd → E → Nat → World → Out E
  | .nil, _, _, _, w => ⟨w, .nil, none⟩
  | .seq x y, r, σ, a, w =>
    let o := mk P x r σ a w
    match o.err with
    | some e => ⟨o.w, .seq o.i .nil, some e⟩
    | none =>
      let q := mk P y r σ a o.w
      ⟨q.w, .seq o.i q.i, q.err⟩
  | .text e, r, σ, a, w => match e σ with
    | .error x => ⟨w, .nil, some x⟩
    | .ok s => ⟨w.add r (.text s) a, .text w.next s e, none⟩
  | .wait e, r, σ, a, w => match e σ with
    | none => ⟨w.add r (.text "") a, .wait w.next "" true e, none⟩
    | some (.error x) => ⟨w, .nil, some x⟩
    | some (.ok s) => ⟨w.add r (.text s) a, .wait w.next s false e, none⟩
  | .elem name k, r, σ, a, w =>
    let o := mk P k r σ (w.next + 1) (w.openElem r name a)
    ⟨o.w, .elem w.next (w.next + 1) name o.i, o.err⟩
  | .place g props k, r, σ, a, w => match place r g with
    | .inPlace =>
      let o := mk P k r (props σ) a w
      ⟨o.w, .here props o.i, o.err⟩
    | .cannotCross => ⟨w, .nil, some (.code "renderer_cannot_cross")⟩
    | _ => match P w.calls with
      | .error m => ⟨{ w with calls := w.calls + 1 }, .nil, some (.user m)⟩
      | .ok c =>
        let o := mk P k g (props σ) (crOf w r g c).stop (w.cross r g c a)
        ⟨o.w, .cross (crOf w r g c) props o.i, o.err⟩
  | .cond c x y, r, σ, a, w =>
    let m := w.next
    match c σ with
    | .error e => ⟨w, .nil, some e⟩
    | .ok true =>
      let o := mk P x r σ m (w.add r cm a)
      ⟨o.w, .cond m true c x y o.i, o.err⟩
    | .ok false =>
      let o := mk P y r σ m (w.add r cm a)
      ⟨o.w, .cond m false c x y o.i, o.err⟩
  | .each items k, r, σ, a, w =>
    let m := w.next
    match items σ with
    | .error e => ⟨w, .nil, some e⟩
    | .ok l =>
      if (l.map (·.1)).Nodup then
        let o := arr (fun σ w => mk P k r σ m w) r m l [] [] (w.add r cm a)
        ⟨o.w, .each m items k (ofL o.l), o.err⟩
      else ⟨w, .nil, some dup⟩
  | .bnd h arg f p k, r, σ, a, w =>
    let m := w.next
    let o := mk P k r σ m (w.add r cm a)
    match o.err with
    | some e => caught (fun σ w => mk P f r σ m w) r σ m h arg f p k .ok o.i .nil e o.w
    | none =>
      if h.pending && busy o.i then
        let v := o.w.next
        let u := mk P p r σ m ((o.w.new r .fragment).apps r v (tops o.i))
        match u.err with
        | some e => caught (fun σ w => mk P f r σ m w) r σ m h arg f p k (.wait v) o.i u.i e u.w
        | none => ⟨u.w, .bnd m h arg f p k (.wait v) o.i u.i, none⟩
      else ⟨o.w, .bnd m h arg f p k .ok o.i .nil, none⟩

/-! ## Updates -/

/-- The scope of what a boundary shows. -/
def shownScope (arg : Err → E → E) (σ : E) : Shown → E
  | .failed e => arg e σ
  | _ => σ

mutual
/-- **Update an instance** of the renderer `r` to a new scope (sec-flush, sec-blocks). The content of a crossing is
    updated with the guest renderer. A boundary that waits shows its content when nothing in it waits any more: the
    `pending` snippet is destroyed, and the nodes of the content are inserted before the marker. -/
def upd (P : Answers) : Inst E → Rd → E → World → Out E
  | .nil, _, _, w => ⟨w, .nil, none⟩
  | .seq a b, r, σ, w =>
    let o := upd P a r σ w
    match o.err with
    | some e => ⟨o.w, .seq o.i b, some e⟩
    | none =>
      let q := upd P b r σ o.w
      ⟨q.w, .seq o.i q.i, q.err⟩
  | .text n s e, r, σ, w => match e σ with
    | .error x => ⟨w, .text n s e, some x⟩
    | .ok s' => ⟨w.on r (·.setText n s'), .text n s' e, none⟩
  | .wait n s b e, r, σ, w => match e σ with
    | none => ⟨w, .wait n s true e, none⟩
    | some (.error x) => ⟨w, .wait n s b e, some x⟩
    | some (.ok s') => ⟨w.on r (·.setText n s'), .wait n s' false e, none⟩
  | .elem n m name k, r, σ, w =>
    let o := upd P k r σ w
    ⟨o.w, .elem n m name o.i, o.err⟩
  | .here props k, r, σ, w =>
    let o := upd P k r (props σ) w
    ⟨o.w, .here props o.i, o.err⟩
  | .cross c props k, _, σ, w =>
    let o := upd P k c.guest (props σ) w
    ⟨o.w, .cross c props o.i, o.err⟩
  | .cond m b c x y k, r, σ, w => match c σ with
    | .error e => ⟨w, .cond m b c x y k, some e⟩
    | .ok b' =>
      if b' = b then
        let o := upd P k r σ w
        ⟨o.w, .cond m b c x y o.i, o.err⟩
      else
        let o := mk P (if b' then x else y) r σ m (kill k r w)
        ⟨o.w, .cond m b' c x y o.i, o.err⟩
  | .each m items t its, r, σ, w => match items σ with
    | .error e => ⟨w, .each m items t its, some e⟩
    | .ok l =>
      if (l.map (·.1)).Nodup then
        let o := updIts P its r l w
        match o.err with
        | some e => ⟨o.w, .each m items t (ofL o.l), some e⟩
        | none =>
          let q := arr (fun σ w => mk P t r σ m w) r m l o.l [] o.w
          ⟨q.w, .each m items t (ofL q.l), q.err⟩
      else ⟨w, .each m items t its, some dup⟩
  | .item key a rest, _, _, w => ⟨w, .item key a rest, none⟩
  | .bnd m h arg f p t st k q, r, σ, w =>
    let o := upd P k r (shownScope arg σ st) w
    match o.err with
    | some e => caught (fun σ w => mk P f r σ m w) r σ m h arg f p t st o.i q e o.w
    | none => match st with
      | .wait v =>
        if busy o.i then
          let u := upd P q r σ o.w
          ⟨u.w, .bnd m h arg f p t (.wait v) o.i u.i, u.err⟩
        else ⟨(kill q r o.w).befs r m (tops o.i), .bnd m h arg f p t .ok o.i .nil, none⟩
      | st => ⟨o.w, .bnd m h arg f p t st o.i q, none⟩

/-- Update the items of an each block that have a key in the new collection, and destroy the others. -/
def updIts (P : Answers) : Inst E → Rd → List (String × E) → World → OutL E
  | .item key a rest, r, l, w => match l.lookup key with
    | none => updIts P rest r l (kill a r w)
    | some σ =>
      let o := upd P a r σ w
      match o.err with
      | some e => ⟨o.w, (key, o.i) :: toL rest, some e⟩
      | none =>
        let q := updIts P rest r l o.w
        ⟨q.w, (key, o.i) :: q.l, q.err⟩
  | _, _, _, w => ⟨w, [], none⟩
end

/-! ## Mounts -/

/-- **`mount`** of a template with the renderer `r` into `target` (sec-custom-renderer-mount): before the anchor when there
    is one, and otherwise before a new marker at the end of the target. The result has the anchor of the content.
    When rendering throws, the content is destroyed. -/
def mount (P : Answers) (t : Tm E) (r : Rd) (σ : E) (target : Nat) (anchor : Option Nat) (w : World) : Nat × Out E :=
  let (a, w) := match anchor with
    | some a => (a, w)
    | none => (w.next, (w.new r cm).app r target w.next)
  let o := mk P t r σ a w
  match o.err with
  | none => (a, o)
  | some e => (a, ⟨kill o.i r o.w, .nil, some e⟩)

end

end SvelteElements.Pkg22CustomRenderers07
