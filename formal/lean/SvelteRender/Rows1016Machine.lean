/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table
  (sec-annex-d-render-rows-1016): the update machine. The instance tree of
  `SvelteRender/ComponentsTree.lean` computes the events of an update directly from the new keys
  (`updL`); the reactivity machine of Annex D.1 has a static effect tree, so it cannot create a
  branch. This file defines a machine that runs the algorithms of the effect tree with a dynamic
  tree, for the effects of component instances:

  * the sources ([[Value]], sec-reactivity-sources) hold the keys of the branch slots; Set
    (sec-set, sec-internalset) compares with SameValueZero (equality on `Option Nat`, as in the
    instance tree) and performs MarkReactions (sec-markreactions): every block effect whose
    [[Deps]] contain the source gets the status `dirty` and is scheduled. The model has no
    [[Deps]] or [[Reactions]]: each block effect has the one source that its slot reads (field
    `s`), and MarkReactions marks every block effect of the tree whose field `s` is the source;
  * a flush (sec-flush, sec-processbatch) traverses the tree in tree order
    (sec-traverseeffecttree): a block effect whose status is `dirty` (IsDirty, sec-isdirty) runs
    (sec-runeffect): it reads its source (the value of field `s`; the recording of the dependency
    by Get, sec-get, is not modelled, since the dependency is fixed) and performs
    UpdateBranchSlot (sec-updatebranchslot) with the key read: a branch whose key is
    SameValueZero to it is kept (step 1), otherwise the new branch is created first
    (CreateEffect of a branch effect, step 3, which instantiates the content of the alternative),
    and then the old branch is destroyed (step 4, DestroyEffect, sec-destroyeffect: its DOM nodes
    are removed, then the teardowns of its effects run). The children of a kept branch are
    visited after the block (step 2.f); a branch created during the traversal is clean and is not
    entered (step 2.a). Then RunUserEffects (sec-runusereffects) runs the user effects that are
    dirty, in tree order;
  * instantiation (sec-instantiatecomponent) creates a component context record in a store
    (sec-component-context-record: [[Parent]], [[Contexts]]), runs the statements of the instance
    script against it (setContext, getContext, hasContext, getAllContexts with GetContextMap,
    sec-getcontextmap, which walks the [[Parent]] links of the store), defers the user effects of
    `onMount`, `onDestroy` and `$effect` (sec-createusereffect step 3), instantiates the template
    (a block effect for each branch slot, run at once, sec-createeffect step 5) and then creates the
    deferred user effects (step 4.c), scheduled and `dirty` (sec-createeffect step 4);
  * `mount` (sec-mount) creates the root effect, the root context (whose [[Parent]] is the context
    of the caller and whose [[Contexts]] is the `context` option) and instantiates the component;
    `unmount` (sec-unmount) destroys the root effect: its DOM is removed, then the teardowns run.

  The machine never reads the instance tree. `SvelteRender/Rows1016Sim.lean` proves that on every
  sequence of operations it logs the events of the instance tree driven by the same operations,
  and `SvelteRender/Rows1016Main.lean` states the theorems.
-/
import SvelteRender.ComponentsLaws

namespace SvelteRender.Upd

open SvelteRender.Comp

/-! ## Component context records -/

/-- A component context record (sec-component-context-record) as far as context is concerned:
    [[Parent]], an index in the store of the machine, and [[Contexts]], `none` while it is
    ~unset~ (sec-getcontextmap). -/
structure CRec (K V : Type) where
  parent : Option Nat
  map : Option (CMap K V)

/-- The component contexts created so far, by index (sec-component-context-record). -/
abbrev Store (K V : Type) := List (CRec K V)

variable {K V : Type}

/-- The [[Contexts]] of the context at `i` and of its ancestors, from it outwards, following
    [[Parent]] (sec-component-context-record). A parent is created before its children, so it
    has a smaller index; a link that does not go down stops the walk. -/
def chainOf (store : Store K V) (i : Nat) : List (Option (CMap K V)) :=
  match store[i]? with
  | none => []
  | some rec => rec.map :: match rec.parent with
    | some j => if j < i then chainOf store j else []
    | none => []
termination_by i
decreasing_by assumption

/-- `chainOf` of an optional context: none outside any component (sec-currentcomponentcontext). -/
def chainOpt (store : Store K V) : Option Nat → List (Option (CMap K V))
  | none => []
  | some i => chainOf store i

/-- Steps 3.a and 3.b of GetContextMap (sec-getcontextmap): the [[Contexts]] of the nearest
    context, from `i` outwards along [[Parent]], whose map is not ~unset~, or a new empty map if
    there is none. -/
def nearest (store : Store K V) (i : Nat) : CMap K V :=
  match store[i]? with
  | none => []
  | some rec => match rec.map with
    | some m => m
    | none => match rec.parent with
      | some j => if j < i then nearest store j else []
      | none => []
termination_by i
decreasing_by assumption

/-- `nearest` from an optional context (step 3.b of sec-getcontextmap: p null). -/
def nearestOpt (store : Store K V) : Option Nat → CMap K V
  | none => []
  | some i => nearest store i

/-- GetContextMap (sec-getcontextmap) for the context at `i`: its [[Contexts]] if set; otherwise
    a new map with the entries of the nearest ancestor whose map is set (step 3), which becomes the
    [[Contexts]] of the context. -/
def getMap (store : Store K V) (i : Nat) : Store K V × CMap K V :=
  match store[i]? with
  | none => (store, [])
  | some rec => match rec.map with
    | some m => (store, m)
    | none =>
      let m := nearestOpt store rec.parent
      (store.set i { rec with map := some m }, m)

/-- Sets the [[Contexts]] of the context at `i` (sec-setcontext step 3). -/
def putMap (store : Store K V) (i : Nat) (m : CMap K V) : Store K V :=
  match store[i]? with
  | none => store
  | some rec => store.set i { rec with map := some m }

/-! ## The effect tree of the machine -/

/-- An effect of the machine (sec-reactivity-effect-records):
    * `user c r k dirty ran td`: the user effect of statement `r` of the instance at `c`
      (sec-createusereffect), with [[Status]] (`dirty` or clean), [[HasRun]] and whether it holds a
      [[Teardown]];
    * `block s c ctx alts dirty key bkey kids`: the block effect of the branch slot at `c`
      (sec-createbranchslot), whose function reads the source `s` and selects one of `alts`; its
      [[Context]] `ctx` (sec-createeffect step 2), its [[Status]], the key of its branch in
      [[Branches]] (`bkey`, none when there is no branch) and the children of that branch effect
      (`kids`, the effects of the instance content of the branch). `key` is instrumentation: the
      key that the last run read; no operation of the machine reads it.
    The effects are the children of their parents in the order of [[Children]] (tree order). -/
inductive MNode (K V : Type) where
  | user (c : Path) (r : Nat) (k : UKind) (dirty ran td : Bool)
  | block (s : Nat) (c : Path) (ctx : Option Nat) (alts : List (Tmpl K V)) (dirty : Bool)
      (key bkey : Option Nat) (kids : List (MNode K V))

/-- The state of the machine: the sources ([[Value]] of the source of each slot key,
    sec-reactivity-sources), the component contexts (sec-component-context-record), the root
    effect of the mounted tree (its context and children, sec-mount step 2.d and
    sec-reactivity-effect-records; none once `unmount` has destroyed it, sec-unmount step 5), and
    the observable events so far (instrumentation). -/
structure MS (K V : Type) where
  src : Nat → Option Nat
  store : Store K V
  root : Option (Option Nat × List (MNode K V))
  log : List (Ev K V)

/-! ## Instantiation -/

section inst
variable [DecidableEq K]

/-- One statement of the instance script of the instance at `c`, whose context is at `i`
    (sec-instantiatecomponent step 4.a): setContext, getContext, hasContext and getAllContexts
    call GetContextMap (sec-setcontext, sec-getcontext, sec-hascontext, sec-getallcontexts); a
    `console.log` and a `$effect.pre` log at once (a `pre` effect runs when it is created,
    sec-createpreeffect; it reads no signal, so it never runs again and has no teardown, and the
    machine does not keep its record); `onMount`, `onDestroy` and `$effect` append to the deferred
    effects (sec-createusereffect step 3.a). -/
def stmtM (c : Path) (i r : Nat) (store : Store K V) :
    Stmt K V → Store K V × List (Ev K V) × List (MNode K V)
  | .set k v => let x := getMap store i; (putMap x.1 i (cset k v x.2), [], [])
  | .get k => let x := getMap store i; (x.1, [.got c r (cget k x.2)], [])
  | .has k => let x := getMap store i; (x.1, [.had c r (cget k x.2).isSome], [])
  | .all => let x := getMap store i; (x.1, [.keys c r (ckeys x.2)], [])
  | .log => (store, [.init c r], [])
  | .pre => (store, [.init c r], [])
  | .onMount cl => (store, [], [.user c r (.onMount cl) true false false])
  | .onDestroy => (store, [], [.user c r .onDestroy true false false])
  | .effect td => (store, [], [.user c r (.effect td) true false false])

/-- The instance script (sec-instantiatecomponent step 4.a), statements numbered from `r`. -/
def scriptM (c : Path) (i : Nat) : Nat → Store K V → List (Stmt K V) →
    Store K V × List (Ev K V) × List (MNode K V)
  | _, store, [] => (store, [], [])
  | r, store, s :: ss =>
    let x := stmtM c i r store s
    let y := scriptM c i (r + 1) x.1 ss
    (y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2)

/-- Whether a key selects an alternative (sec-updatebranchslot: render is not empty). -/
def selects (alts : List (Tmpl K V)) (key : Option Nat) : Bool := hasAlt alts key

mutual
/-- InstantiateComponent and the instantiation of a branch slot, at `p`, with the current
    component context `cur` and the sources `src` (sec-instantiatecomponent,
    sec-createbranchslot): the new store, the events and the effects appended to the children of
    the current effect. A component: a new context whose [[Parent]] is `cur` (step 2), its script
    (step 4.a), its template in its context (step 4.b), then its deferred user effects (step 4.c).
    A branch slot: its block effect, created and run at once (sec-createeffect step 5): it reads
    its source and performs UpdateBranchSlot with no branch yet (step 3: the branch of the key, if
    it selects an alternative). -/
def instM (src : Nat → Option Nat) (cur : Option Nat) (p : Path) :
    Tmpl K V → Store K V → Store K V × List (Ev K V) × List (MNode K V)
  | .comp S b, store =>
    let i := store.length
    let x := scriptM p i 0 (store ++ [⟨cur, none⟩]) S
    let y := instLM src (some i) p 0 b x.1
    (y.1, x.2.1 ++ y.2.1, y.2.2 ++ x.2.2)
  | .slot s alts, store =>
    let y := selM src cur p (src s) 0 alts store
    (y.1, y.2.1, [.block s p cur alts false (src s) (if selects alts (src s) then src s else none) y.2.2])

/-- The nodes of a fragment at `p` from position `i`, in order (sec-instantiatefragment). -/
def instLM (src : Nat → Option Nat) (cur : Option Nat) (p : Path) (i : Nat) :
    List (Tmpl K V) → Store K V → Store K V × List (Ev K V) × List (MNode K V)
  | [], store => (store, [], [])
  | t :: ts, store =>
    let x := instM src cur (p ++ [i]) t store
    let y := instLM src cur p (i + 1) ts x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2)

/-- Step 3 of UpdateBranchSlot (sec-updatebranchslot): CreateEffect of the branch effect of the
    alternative that `key` selects, at `p ++ [key]`, whose run instantiates it; nothing if the key
    selects no alternative (render is empty). -/
def selM (src : Nat → Option Nat) (cur : Option Nat) (p : Path) (key : Option Nat) (i : Nat) :
    List (Tmpl K V) → Store K V → Store K V × List (Ev K V) × List (MNode K V)
  | [], store => (store, [], [])
  | t :: ts, store =>
    if key = some i then instM src cur (p ++ [i]) t store else selM src cur p key (i + 1) ts store
end

end inst

/-! ## Set, flush, destruction -/

mutual
/-- MarkReactions of a change of source `i` (sec-markreactions step 1.d): every block effect that
    depends on it gets the status `dirty` (and is scheduled, sec-scheduleeffect). -/
def markN (i : Nat) : MNode K V → MNode K V
  | .user c r k d ran td => .user c r k d ran td
  | .block s c ctx alts d key bkey kids => .block s c ctx alts (d || decide (s = i)) key bkey (markL i kids)

/-- `markN` of the children, in order (sec-markreactions step 1.d). -/
def markL (i : Nat) : List (MNode K V) → List (MNode K V)
  | [] => []
  | n :: ns => markN i n :: markL i ns
end

mutual
/-- DestroyEffect of the descendants (sec-destroyeffect step 2, sec-destroyeffectchildren): the
    children in order, each one's descendants before its own teardown (step 5); a user effect that
    holds a teardown calls it. The DOM nodes are removed by the topmost destroyed effect (step 1),
    before. -/
def destroyN : MNode K V → List (Ev K V)
  | .user c r _ _ _ td => if td then [.teardown c r] else []
  | .block _ _ _ _ _ _ _ kids => destroyL kids

/-- `destroyN` of the children, in order (sec-destroyeffectchildren). -/
def destroyL : List (MNode K V) → List (Ev K V)
  | [] => []
  | n :: ns => destroyN n ++ destroyL ns
end

/-- Step 4 of UpdateBranchSlot (sec-updatebranchslot) for the branch of key `bkey` with children
    `kids`: DestroyEffect of the branch effect (sec-destroyeffect): its DOM nodes are removed
    (step 1), then its descendants are destroyed (step 2). -/
def destroyBr (c : Path) (bkey : Option Nat) (kids : List (MNode K V)) : List (Ev K V) :=
  match bkey with
  | some a => .removed (c ++ [a]) :: destroyL kids
  | none => destroyL kids

/-- Step 1 of UpdateBranchSlot (sec-updatebranchslot): whether the branch of key `bkey` is selected by `key`
    (SameValueZero, equality on keys). -/
def keeps (bkey key : Option Nat) : Bool :=
  match bkey with
  | some a => decide (key = some a)
  | none => false

section flush
variable [DecidableEq K]

mutual
/-- TraverseEffectTree (sec-traverseeffecttree) for one effect, in tree order: a user effect is
    left for RunUserEffects (step 2.d); a block effect runs if IsDirty (step 2.e: its status is
    `dirty`, sec-isdirty step 3), and then the children of its branch are visited (step 2.f),
    unless the run created the branch, which is clean (step 2.a). A run of a block effect
    (sec-runeffect: status clean, step 5) reads its source and performs UpdateBranchSlot
    (sec-updatebranchslot): a branch whose key is the key read is kept (step 1); otherwise the
    branch of the new key is created (step 3), and then the old branch is destroyed (step 4). -/
def travN (src : Nat → Option Nat) : MNode K V → Store K V → Store K V × List (Ev K V) × MNode K V
  | .user c r k d ran td, store => (store, [], .user c r k d ran td)
  | .block s c ctx alts d key bkey kids, store =>
    if d then
      if keeps bkey (src s) then
        let y := travL src kids store
        (y.1, y.2.1, .block s c ctx alts false (src s) bkey y.2.2)
      else
        let x := selM src ctx c (src s) 0 alts store
        (x.1, x.2.1 ++ destroyBr c bkey kids,
          .block s c ctx alts false (src s) (if selects alts (src s) then src s else none) x.2.2)
    else
      let y := travL src kids store
      (y.1, y.2.1, .block s c ctx alts false key bkey y.2.2)

/-- `travN` of the children, in order (sec-traverseeffecttree step 2). -/
def travL (src : Nat → Option Nat) : List (MNode K V) → Store K V →
    Store K V × List (Ev K V) × List (MNode K V)
  | [], store => (store, [], [])
  | n :: ns, store =>
    let x := travN src n store
    let y := travL src ns x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)
end

end flush

mutual
/-- RunUserEffects (sec-runusereffects) for one effect: a user effect whose status is `dirty`
    runs (IsDirty, sec-isdirty; RunEffect, sec-runeffect): its callback logs if it is one that
    logs, its status becomes clean, [[HasRun]] true, and it holds the teardown that the callback
    returns (step 8 of sec-runeffect). -/
def runN : MNode K V → List (Ev K V) × MNode K V
  | .user c r k d ran td =>
    if d then ((if k.logsRun then [.run c r] else []), .user c r k false true k.teardown)
    else ([], .user c r k d ran td)
  | .block s c ctx alts d key bkey kids =>
    let y := runL kids
    (y.1, .block s c ctx alts d key bkey y.2)

/-- `runN` of the children, in tree order (sec-runusereffects). -/
def runL : List (MNode K V) → List (Ev K V) × List (MNode K V)
  | [] => ([], [])
  | n :: ns =>
    let x := runN n
    let y := runL ns
    (x.1 ++ y.1, x.2 :: y.2)
end

/-! ## Operations -/

/-- The index of the innermost of a list of contexts placed by `storeOf` (none for no context):
    the [[Parent]] of the root context of `mount` (sec-mount step 2.b,
    sec-component-context-record). -/
def topOf (l : List (Option (CMap K V))) : Option Nat :=
  match l.length with
  | 0 => none
  | n + 1 => some n

/-- The component contexts of the caller of `mount` (sec-mount step 2.b), from the outermost: each
    is the [[Parent]] of the next. -/
def storeOf : List (Option (CMap K V)) → Store K V
  | [] => []
  | m :: ms => storeOf ms ++ [⟨topOf ms, m⟩]

section ops
variable [DecidableEq K]

/-- `mount` (sec-mount): the sources start with the values `src`; the root effect is created and
    runs at once (sec-createeffect step 5): the root context, whose [[Parent]] is the context of the
    caller (`caller`, from it outwards) and whose [[Contexts]] is the `context` option (step 2.b),
    and the instantiation of the component (step 2.d). Its user effects are scheduled. -/
def mountM (src : Nat → Option Nat) (caller : List (Option (CMap K V))) (opt : Option (CMap K V))
    (t : Tmpl K V) : MS K V :=
  let store := storeOf caller ++ [⟨topOf caller, opt⟩]
  let x := instM src (some caller.length) [] t store
  ⟨src, x.1, some (some caller.length, x.2.2), x.2.1⟩

/-- Set (sec-set, sec-internalset) of the source `i` to the key `v` from outside any reaction (an
    event handler): an equal value (SameValueZero) is no change (step 1 of sec-internalset);
    otherwise the value changes and MarkReactions marks the block effects that depend on it. -/
def setM (i : Nat) (v : Option Nat) (st : MS K V) : MS K V :=
  if st.src i = v then st
  else { st with src := fun j => if j = i then v else st.src j,
                 root := st.root.map (fun r => (r.1, markL i r.2)) }

/-- `flushSync()` (sec-flush, sec-flushbatch, sec-processbatch): the traversal of the tree
    (sec-traverseeffecttree), then RunUserEffects (sec-runusereffects). Since the effects of the
    machine write no source, one batch is processed, in one round. -/
def flushM (st : MS K V) : MS K V :=
  match st.root with
  | none => st
  | some (cx, kids) =>
    let x := travL st.src kids st.store
    let y := runL x.2.2
    { st with store := x.1, root := some (cx, y.2), log := st.log ++ x.2.1 ++ y.1 }

/-- `unmount` without `outro` (sec-unmount step 5): DestroyEffect of the root effect
    (sec-destroyeffect): the DOM of the root instance is removed (step 1), then its descendants are
    destroyed (step 2). -/
def unmountM (st : MS K V) : MS K V :=
  match st.root with
  | none => st
  | some (_, kids) => { st with root := none, log := st.log ++ (.removed [] :: destroyL kids) }

/-- The operations from outside the mounted tree: a write of a source from an event handler
    (sec-set), `flushSync()` (sec-flush) and `unmount` (sec-unmount). -/
inductive Op where
  | set (i : Nat) (v : Option Nat)
  | flush
  | unmount

/-- An operation of the machine: `setM` (sec-set), `flushM` (sec-flush), `unmountM`
    (sec-unmount). -/
def Op.run : Op → MS K V → MS K V
  | .set i v, st => setM i v st
  | .flush, st => flushM st
  | .unmount, st => unmountM st

/-- The states that the machine reaches from a mount (sec-mount) by any sequence of writes
    (sec-set), flushes (sec-flush) and `unmount` (sec-unmount). -/
inductive MReach (src : Nat → Option Nat) (caller : List (Option (CMap K V)))
    (opt : Option (CMap K V)) (t : Tmpl K V) : MS K V → Prop
  | mount : MReach src caller opt t (mountM src caller opt t)
  | op {st : MS K V} (o : Op) : MReach src caller opt t st → MReach src caller opt t (o.run st)

end ops

/-! ## The instance tree driven by the same operations -/

/-- The state of the instance tree of `SvelteRender/ComponentsTree.lean`
    (sec-annex-d-render-components) driven by the operations of the machine: the current keys
    (sec-reactivity-sources), the effects (none after `unmount`, sec-unmount) and the events so
    far. -/
structure TS (K V : Type) where
  keys : Nat → Option Nat
  effs : Option (List (Eff K V))
  log : List (Ev K V)

section tree
variable [DecidableEq K]

/-- The instance tree after `mount` (sec-annex-d-render-components): the events of the
    instantiation, its effects, not flushed. -/
def treeMount (src : Nat → Option Nat) (caller : List (Option (CMap K V))) (opt : Option (CMap K V))
    (t : Tmpl K V) : TS K V :=
  ⟨src, some (mount src caller opt t).2, (mount src caller opt t).1⟩

/-- An operation on the instance tree (sec-annex-d-render-components): a write changes the keys
    (sec-set); a flush is `step` with the current keys (the update of the block effects,
    sec-updatebranchslot, then the user effects that have not run, sec-runusereffects); `unmount`
    is `unmount` (sec-unmount step 5). -/
def treeOp : Op → TS K V → TS K V
  | .set i v, ts => { ts with keys := fun j => if j = i then v else ts.keys j }
  | .flush, ts => match ts.effs with
    | none => ts
    | some effs => ⟨ts.keys, some (step ts.keys effs).2, ts.log ++ (step ts.keys effs).1⟩
  | .unmount, ts => match ts.effs with
    | none => ts
    | some effs => ⟨ts.keys, none, ts.log ++ unmount effs⟩

end tree

end SvelteRender.Upd
