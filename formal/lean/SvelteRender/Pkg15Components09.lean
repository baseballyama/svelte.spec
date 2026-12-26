/-
  Annex D.6 (SvelteRender), package 15-components-09: a page with several targets, on which any number of root
  instances are mounted, hydrated and unmounted (sec-mount-functions).

  The components, their state, effects and blocks are those of package 15-components-08: the content of a root
  is one tree of its `World`, created by its `mount`, updated by its passes and flushes, and destroyed by its
  `unmount`. This file adds what surrounds the content:

  * the child nodes of every target, as a list that changes only by insertions before a node and by removals.
    The nodes are those of the page itself, the nodes of the instances, the anchor of each block
    (sec-createbranchslot), and the empty Text node that `mount` appends when it gets no `anchor`;
  * the instance exports objects (sec-component-instance-exports) on a heap, and what the code of the page holds:
    the values that `mount` and `hydrate` returned, those that `bind:this` gives, and objects of its own;
  * the association of exports objects with mounted roots (sec-mount step 3, sec-unmount steps 1 and 2);
  * the promises that `unmount` returns, and the warning of development mode.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components08

namespace SvelteRender.Pkg15Components09

open SvelteRender.Comp (Path)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Eff Sub Blk World Ev St Made)

/-! ## Nodes and lists of child nodes -/

/-- A child node of a target (sec-mount): a node `i` of the page itself; the server output `i` of a component,
    with its markers (sec-hydration-markers); the node `n` of the root `k`, the marker of an instance or an
    element (`Made`); the anchor of the block at the place `p` of the root `k` (sec-createbranchslot); the
    auxiliary node of the root `k`: the empty Text node of sec-mount step 2.a, or the closing marker of the
    adopted server output. -/
inductive Nd where
  | user (i : Nat)
  | srv (i : Nat)
  | own (k n : Nat)
  | cut (k : Nat) (p : Path)
  | aux (k : Nat)
deriving DecidableEq

/-- Whether the node was created by the root `k`. See sec-mount. -/
def Nd.of (k : Nat) : Nd → Bool
  | .own k' _ | .cut k' _ | .aux k' => k' == k
  | _ => false

/-- Whether the node is a server output. See sec-hydrate step 2. -/
def Nd.isSrv : Nd → Bool
  | .srv _ => true
  | _ => false

/-- `parent.insertBefore(x, a)` on the child nodes of the parent. (If `a` is no child node, which no page
    does, `x` is appended.) See sec-mount. -/
def insertBefore (x a : Nd) : List Nd → List Nd
  | [] => [x]
  | y :: ys => if y = a then x :: y :: ys else y :: insertBefore x a ys

/-- A fragment is inserted before `a`: its nodes one after the other. See sec-instantiatefragment. -/
def insertAll (L : List Nd) (a : Nd) (c : List Nd) : List Nd := L.foldl (fun c x => insertBefore x a c) c

/-- Each node of `L` that is not yet a child node is inserted before the node that follows it in `L`; the last
    first. See sec-updatebranchslot. -/
def addMissing : List Nd → List Nd → List Nd
  | [], c => c
  | x :: xs, c =>
    let c1 := addMissing xs c
    if c1.contains x then c1
    else match xs with
      | [] => c1 ++ [x]
      | a :: _ => insertBefore x a c1

/-! ## The nodes of a tree in document order -/

mutual
/-- What the template node contributes to its fragment, in document order: `true` for a node, `false` for a block.
    See sec-instantiatefragment. -/
def slots : Tmpl → List Bool
  | .comp _ _ body => true :: slotsL body
  | .el _ _ => [true]
  | .iff _ _ _ => [false]

/-- `slots` of the nodes of a fragment. See sec-instantiatefragment. -/
def slotsL : List Tmpl → List Bool
  | [] => []
  | t :: ts => slots t ++ slotsL ts
end

/-- The nodes `ns` and the contents `bs` of the blocks of a fragment, in the order that the template says.
    See sec-instantiatefragment. -/
def weave : List Bool → List Nd → List (List Nd) → List Nd
  | true :: s, n :: ns, bs => n :: weave s ns bs
  | false :: s, ns, b :: bs => b ++ weave s ns bs
  | _, ns, bs => ns ++ bs.flatten

/-- The template of the branch `j` of a block. See sec-createbranchslot. -/
def Blk.branch (b : Blk) (j : Nat) : List Tmpl := if j = 0 then b.thens else b.elses

mutual
/-- The nodes of a branch with the template `ts`, in document order; none while the branch is offscreen
    (sec-runeagerblocks). -/
def laySub (k : Nat) (ts : List Tmpl) : Sub → List Nd
  | .mk _ sh _ _ ns kids => if sh then weave (slotsL ts) (ns.map (.own k)) (layBlocks k kids) else []

/-- The nodes of the branches of a block. See sec-createbranchslot. -/
def laySubs (k : Nat) (b : Blk) : List Sub → List Nd
  | [] => []
  | x :: xs => laySub k (Blk.branch b x.key) x ++ laySubs k b xs

/-- For each block of a fragment, the nodes of its branches, in the order of their creation, and then its
    anchor, before which each of them was inserted. See sec-createbranchslot, sec-updatebranchslot. -/
def layBlocks (k : Nat) : List Eff → List (List Nd)
  | [] => []
  | .user _ :: es => layBlocks k es
  | .block b _ subs :: es => (laySubs k b subs ++ [.cut k b.path]) :: layBlocks k es
end

/-- The nodes of the trees of a root. See sec-mount. -/
def layTrees (k : Nat) (ts : List Tmpl) : List Sub → List Nd
  | [] => []
  | x :: xs => laySub k ts x ++ layTrees k ts xs

/-! ## The page -/

/-- An instance export (sec-component-instance-exports): a constant, or a function that runs code in the scope of
    its instance. -/
inductive Export where
  | const (v : Nat)
  | fn (ops : List Op)

/-- The exports that a component declares, by name. See sec-component-instance-exports. -/
abbrev Names := List (String × Export)

/-- The exports of the component of the element at each place of a program; a place without an entry stands for
    a component without exports. See sec-component-instance-exports. -/
abbrev Exports := List (Path × Names)

/-- The exports that the component at the place `p` declares. See sec-component-instance-exports. -/
def Exports.at (x : Exports) (p : Path) : Names := (x.lookup p).getD []

/-- An object: the exports object of the instance `n` of the root `k`, or an object of the page.
    See sec-instantiatecomponent step 4.d. -/
inductive Obj where
  | exports (k n : Nat) (names : Names)
  | plain

/-- A root (sec-mount): the name `key` of the `mount` or `hydrate` call, its target, the component, the exports
    of its elements, whether the call has an auxiliary node, and the state and the tree of its content. -/
structure Root where
  key : Nat
  target : Nat
  comp : Tmpl
  exports : Exports
  tail : Bool
  w : World

/-- The nodes of the content of the root, in document order. See sec-mount. -/
def Root.lay (r : Root) (w : World) : List Nd := layTrees r.key [r.comp] w.roots

/-- What the page logs: an event of the root `k`, the warning `lifecycle_double_unmount`
    (component.unmount.not-mounted), or the value of an exported constant. -/
inductive Out where
  | ev (k : Nat) (e : Ev)
  | warn
  | got (v : Nat)
deriving DecidableEq

/-- What the code of the page can pass to `unmount`, or call an export of: the value that the call `k` of
    `mount` or `hydrate` returned, the value that `bind:this` gives for the instance `n` of the root `k`, an
    object of the page, or a value that is no object. See sec-unmount. -/
inductive Arg where
  | ret (k : Nat)
  | inst (k n : Nat)
  | plain (i : Nat)
  | prim

/-- The page: the child nodes of each target, the roots in the order of their creation (a root that has been
    unmounted keeps its state, since its exported functions can still be called), the objects, the
    variables of the page with the numbers of the objects that they hold (`ret` and `plain`), the
    association of exports objects with mounted roots (sec-mount step 3), the promises that `unmount`
    returned (whether they are resolved), those that wait for the outros of a root, and the log. -/
structure Page where
  kids : Nat → List Nd := fun _ => []
  roots : List Root := []
  heap : List Obj := []
  rets : List (Nat × Nat) := []
  plains : List (Nat × Nat) := []
  mounted : List (Nat × Nat) := []
  proms : List Bool := []
  waits : List (Nat × Nat) := []
  log : List Out := []

/-- Whether the object is the exports object of the instance `n` of the root `k`.
    See sec-component-instance-exports. -/
def Obj.is (k n : Nat) : Obj → Bool
  | .exports k' n' _ => k' == k && n' == n
  | .plain => false

/-- The object that a value is, by its number in the heap; none if it is no object. See sec-unmount. -/
def Page.ref (p : Page) : Arg → Option Nat
  | .ret k => p.rets.lookup k
  | .inst k n => p.heap.findIdx? (Obj.is k n)
  | .plain i => p.plains.lookup i
  | .prim => none

/-- The object of a value. See sec-component-instance-exports. -/
def Page.obj (p : Page) (v : Arg) : Option Obj := (p.ref v).bind fun i => p.heap[i]?

/-- The mounted root whose exports object is `v`. See sec-unmount step 1. -/
def Page.hit (p : Page) (v : Arg) : Option Nat := (p.ref v).bind fun i => p.mounted.lookup i

/-! ## Changes of the content -/

/-- The exports object of the node `n` of the root, if it is an instance: it has the names that its component
    exports, possibly none. See sec-instantiatecomponent step 4.d. -/
def objOf (r : Root) (w : World) (n : Nat) : Option Obj :=
  (w.s.made[n]?).bind fun m => if m.isInst then some (.exports r.key n (r.exports.at m.path)) else none

/-- The exports objects of the instances that have been created since `n` nodes existed
    (sec-instantiatecomponent step 4.d): one for each, whether it exports something or not. (The clause creates
    the object at the end of the initialization; nothing can observe the order.) -/
def newObjs (r : Root) (n : Nat) (w : World) : List Obj :=
  (List.range' n (w.s.made.length - n)).filterMap (objOf r w)

/-- The child nodes of the target of `r` when its content changes from that of `r.w` to that of `w`: the nodes
    that are not in the content any more are removed, and the new ones are inserted before the node that
    follows them. When the tree has been destroyed, the auxiliary node of `mount` is removed too
    (sec-unmount). -/
def move (r : Root) (w : World) (c : List Nd) : List Nd :=
  let old := r.lay r.w
  let new := r.lay w
  let c1 := addMissing new (c.filter fun y => !(old.contains y && !new.contains y))
  if w.roots.isEmpty then c1.filter (· != .aux r.key) else c1

/-- The roots get new states: the targets and the heap change with them. `ms` lists every root with its new
    state. See sec-flushbatch, sec-unmount. -/
def Page.commit (p : Page) (ms : List (Root × World)) : Page :=
  { p with
    roots := ms.map fun m => { m.1 with w := m.2 }
    kids := ms.foldl (fun f m t => if t = m.1.target then move m.1 m.2 (f t) else f t) p.kids
    heap := p.heap ++ ms.flatMap fun m => newObjs m.1 m.1.w.s.made.length m.2 }

/-- What the root `k` has logged between two of its states. See sec-mount-functions. -/
def diff (k : Nat) (w w' : World) : List Out := (w'.s.log.drop w.s.log.length).map (.ev k)

/-- Only the root `k` gets a new state. See sec-unmount. -/
def Page.only (p : Page) (k : Nat) (f : World → World) : Page :=
  { p.commit (p.roots.map fun r => (r, if r.key = k then f r.w else r.w)) with
    log := p.log ++ p.roots.flatMap fun r => if r.key = k then diff k r.w (f r.w) else [] }

/-! ## Flushes -/

/-- A root in a flush: its state when the flush began, its state now, and whether its last batch has found
    nothing to run. See sec-flushbatch. -/
abbrev Run := Root × World × Bool

/-- The traversal of one batch, for one root: `Pkg15Components08.round` up to its user effects.
    See sec-traverseeffecttree. -/
def traverse (x : Run) : Run :=
  if x.2.2 then x
  else
    let w := x.2.1.pass .flush
    (x.1, w, (w.active.filter (Pkg15Components08.dirty w.s)).isEmpty)

/-- The user effects of the batch, for one root (sec-runusereffects). -/
def runEffects (x : Run) : Run :=
  if x.2.2 then x
  else (x.1, (x.2.1.active.filter (Pkg15Components08.dirty x.2.1.s)).foldl Pkg15Components08.runOne x.2.1, false)

/-- What the roots log in one part of a batch. See sec-processbatch. -/
def diffs (f : Run → Run) (l : List Run) : List Out := l.flatMap fun x => diff x.1.key x.2.1 (f x).2.1

/-- A flush of the page with at most `n` batches: a batch traverses the trees of all roots, and then runs the user
    effects that it has found in them, root after root (sec-processbatch). `none` stands for the error
    `effect_update_depth_exceeded` (batch.depth-limit). -/
def batches : Nat → List Run → List Out → Option (List Run × List Out)
  | 0, _, _ => none
  | n + 1, l, out =>
    let l1 := l.map traverse
    let out1 := out ++ diffs traverse l
    if l1.all (·.2.2) then some (l1, out1)
    else batches n (l1.map runEffects) (out1 ++ diffs runEffects l1)

/-! ## The operations of a page -/

/-- What `mount` and `hydrate` have in common (sec-mount steps 2 to 4): the component is instantiated, the exports
    object of the root instance (the first instance of the root) is associated with the root, and returned.
    `kids` gives the child nodes of the target from the nodes of the content. -/
def Page.start (p : Page) (k t : Nat) (tail : Bool) (props : List Nat) (script : List Stmt) (body : List Tmpl)
    (x : Exports) (kids : List Nd → List Nd) : Page :=
  let r : Root := ⟨k, t, .comp props script body, x, tail, Pkg15Components08.mount {} props script body⟩
  let ret := p.heap.length
  { p with
    kids := fun t' => if t' = t then kids (r.lay r.w) else p.kids t'
    roots := p.roots ++ [r]
    heap := p.heap ++ newObjs r 0 r.w
    rets := (k, ret) :: p.rets
    mounted := (ret, k) :: p.mounted
    log := p.log ++ diff k {} r.w }

/-- The first server output among the child nodes is replaced by `L`: the instance adopts its nodes
    (sec-hydrateroot). -/
def adopt (L : List Nd) : List Nd → List Nd
  | [] => []
  | y :: ys => if y.isSrv then L ++ ys else y :: adopt L ys

/-- The child nodes `c` of the target after `mount` has inserted the content `L` of the root `k` before the anchor: the option
    `a`, or an empty Text node appended to the target (sec-mount step 2.a). -/
def mountAt (k : Nat) (a : Option Nd) (c L : List Nd) : List Nd :=
  match a with
  | none => insertAll L (.aux k) (c ++ [.aux k])
  | some a => insertAll L a c

/-- `unmount(v, { outro })` (sec-unmount). The new promise is the last of the page. DestroyEffect of the root, or
    PauseEffect, is `Pkg15Components08.unmount`; the promise is resolved when the tree has been destroyed.
    `dev`: development mode. -/
def Page.unmount (dev : Bool) (p : Page) (v : Arg) (outro : Bool) : Page :=
  match p.hit v with
  | none => { p with log := p.log ++ (if dev then [.warn] else []), proms := p.proms ++ [true] }
  | some k =>
    let q := p.only k fun w => Pkg15Components08.unmount w 0 outro
    let gone := q.roots.all fun r => r.key != k || r.w.roots.isEmpty
    { q with
      mounted := p.mounted.filter (·.2 != k)
      proms := p.proms ++ [gone]
      waits := if gone then p.waits else (k, p.proms.length) :: p.waits }

/-- The code of the page uses the export `name` of the object `v`: it reads the constant, or calls the function,
    which runs in the scope of the instance (sec-component-instance-exports). `none` if there is none. -/
def Page.call (p : Page) (v : Arg) (name : String) : Option Page :=
  match p.obj v with
  | some (.exports k n names) =>
    match names.lookup name with
    | some (.const c) => some { p with log := p.log ++ [.got c] }
    | some (.fn ops) => some (p.only k fun w => Pkg15Components08.act w n ops)
    | none => none
  | _ => none

/-- A flush of the page (sec-flushbatch). -/
def Page.flush (limit : Nat) (p : Page) : Option Page :=
  match batches limit (p.roots.map fun r => (r, r.w, false)) p.log with
  | some (l, out) => some { p.commit (l.map fun x => (x.1, x.2.1)) with log := out }
  | none => none

/-- The outros that play have ended: their content is removed, and the promises that wait for a root are
    resolved after that (sec-unmount step 4.a). -/
def Page.finish (p : Page) : Page :=
  let q := p.commit (p.roots.map fun r => (r, r.w.pass .finish))
  let over (k : Nat) := q.roots.all fun r => r.key != k || r.w.roots.isEmpty
  { q with
    proms := (p.waits.filter fun x => over x.1).foldl (fun ps x => ps.set x.2 true) p.proms
    waits := p.waits.filter fun x => !over x.1
    log := p.log ++ p.roots.flatMap fun r => diff r.key r.w (r.w.pass .finish) }

/-- What happens to a page:
    * `put t x b`: the page inserts its node, or the server output of a component, `x` into the target `t`, before
      the child node `b` or at the end; `take t x`: it removes the node;
    * `mount k t a props script body x`: `const app_k = mount(C, { target: t, anchor: a, props })`, for the
      component with the script, the template and, at each place, the exports `x`; `hydrate`: the same with
      `hydrate`;
    * `plain i`: the page creates an object;
    * `unmount v o`: `unmount(v, { outro: o })`; `call v name`: the use of an export;
    * `flush`, and `finish`: the end of the outros that play.
    See sec-mount-functions. -/
inductive Event where
  | put (t : Nat) (x : Nd) (b : Option Nd)
  | take (t : Nat) (x : Nd)
  | mount (k t : Nat) (a : Option Nd) (props : List Nat) (script : List Stmt) (body : List Tmpl) (x : Exports)
  | hydrate (k t : Nat) (props : List Nat) (script : List Stmt) (body : List Tmpl) (x : Exports)
  | plain (i : Nat)
  | unmount (v : Arg) (outro : Bool)
  | call (v : Arg) (name : String)
  | flush
  | finish

/-- Whether the node belongs to the page itself. See sec-mount. -/
def Nd.foreign : Nd → Bool
  | .user _ | .srv _ => true
  | _ => false

/-- One event. `none` if the event is not possible: the name of a call is used twice, a node is inserted before a
    node that is no child node of the target, `hydrate` finds no server output (hydration then fails,
    sec-hydrate step 3), an export does not exist, or a flush does not end. See sec-mount-functions. -/
def step (dev : Bool) (limit : Nat) (p : Page) : Event → Option Page
  | .put t x b =>
    if x.foreign && !(p.kids t).contains x && b.all (p.kids t).contains then
      some { p with kids := fun t' => if t' = t then (match b with
        | none => p.kids t ++ [x]
        | some b => insertBefore x b (p.kids t)) else p.kids t' }
    else none
  | .take t x =>
    if x.foreign then some { p with kids := fun t' => if t' = t then (p.kids t).filter (· != x) else p.kids t' } else none
  | .mount k t a props script body x =>
    if (p.roots.all fun r => r.key != k) && a.all (p.kids t).contains then
      some (p.start k t a.isNone props script body x (mountAt k a (p.kids t)))
    else none
  | .hydrate k t props script body x =>
    if (p.roots.all fun r => r.key != k) && (p.kids t).any Nd.isSrv then
      some (p.start k t true props script body x fun L => adopt (L ++ [.aux k]) (p.kids t))
    else none
  | .plain i => some { p with heap := p.heap ++ [.plain], plains := (i, p.heap.length) :: p.plains }
  | .unmount v o => some (p.unmount dev v o)
  | .call v name => p.call v name
  | .flush => p.flush limit
  | .finish => some p.finish

/-- A sequence of events. See sec-mount-functions. -/
def run (dev : Bool) (limit : Nat) : List Event → Page → Option Page
  | [], p => some p
  | e :: es, p => (step dev limit p e).bind (run dev limit es)

/-! ## What the theorems speak about -/

/-- The value is what the call `k` of `mount` or `hydrate` returned, or what `bind:this` gives for the root
    instance of `k`. See sec-unmount. -/
def Arg.root (k : Nat) : Arg → Bool
  | .ret k' => k' == k
  | .inst k' n => k' == k && n == 0
  | _ => false

/-- Whether the root `k` is mounted after the events, as the text of sec-unmount step 1 says it: it has been
    created by `mount` or `hydrate`, and no `unmount` of its exports object was called since. -/
def isMounted (k : Nat) (es : List Event) : Bool :=
  es.foldl (fun b e => match e with
    | .mount k' .. | .hydrate k' .. => b || k' == k
    | .unmount v _ => b && !v.root k
    | _ => b) false

/-- Whether the value belongs to the root `k`: it is the exports object of one of its instances.
    See component.unmount.no-residue. -/
def Arg.about (k : Nat) : Arg → Bool
  | .ret k' | .inst k' _ => k' == k
  | _ => false

/-- Whether the event is one of the root `k`: the call of `mount`, or an `unmount` or a call of an export with
    one of its objects. Without the call of `mount`, none of them exists. See component.unmount.no-residue. -/
def Event.about (k : Nat) : Event → Bool
  | .mount k' .. | .hydrate k' .. => k' == k
  | .unmount v _ | .call v _ => v.about k
  | _ => false

/-- Whether the event places something before a node of the root `k`. See component.unmount.no-residue. -/
def Event.near (k : Nat) : Event → Bool
  | .put _ _ b => b.any (Nd.of k)
  | .mount _ _ a .. => a.any (Nd.of k)
  | _ => false

/-- Whether the event is a call of `hydrate` for the root `k`. See sec-hydrate. -/
def Event.hydrates (k : Nat) : Event → Bool
  | .hydrate k' .. => k' == k
  | _ => false

end SvelteRender.Pkg15Components09
