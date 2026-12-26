/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: `bind:this` on a page of components, blocks and each items
  (sec-bind-this, sec-bindthis).

  `BindEventsBindings.lean` has the render effect and the teardown of one BindThis on a function from places to element
  identities. This model has the whole page: the effect tree with the BindThis effects of the elements and component
  instances in it, the effects of the components, the blocks that create and destroy content, the accessors of a directive
  (a member chain with optional reads, or two functions), and the two views of the state that the reads use (the current
  values and the teardown view).

  A template (`Tm`) and the live content (`Live`, the effect tree) are lists of siblings: the last field of each
  constructor is the rest of the list. `create` and `update` compute the new content and the operations (`Op`) of the
  phases of a flush, in order; `exec` performs an operation on the state. The requirements are about the operations and
  about the states that they lead to.
-/

namespace SvelteRender.Pkg11Bindings08

/-! ## Values and places -/

/-- What a `bind:this` directive is bound to: an element, or a component instance object (`inst`); each has its own
    `id`. (sec-bind-this) -/
structure Tgt where
  id : Nat
  inst : Bool
  deriving DecidableEq, Repr

/-- A value of a place: `undefined`, `null`, a bound element or instance, a state proxy whose underlying object is one,
    an object of the program, or another value. (sec-bind-this, sec-state-proxies) -/
inductive Val where
  | undef
  | null
  | ref (t : Tgt)
  | proxy (t : Tgt)
  | obj (n : Nat)
  | prim (n : Nat)
  deriving DecidableEq, Repr

/-- Whether a value is a **reference** to `t`: `t` itself or a state proxy whose underlying object is `t`.
    (sec-bind-this, bind.this.destroy) -/
def refersTo (v : Val) (t : Tgt) : Bool :=
  match v with
  | .ref u | .proxy u => decide (u = t)
  | _ => false

/-- Whether a value is `undefined` or `null`. (bind.this.nullish-object) -/
def Val.nullish : Val → Bool
  | .undef | .null => true
  | _ => false

/-- A property key: a name, or the value or index of an each item. (sec-bind-this) -/
inductive Key where
  | s (name : String)
  | n (i : Nat)
  deriving DecidableEq, Repr

/-- A place: a property of an object. A variable is a property of an object that is never nullish. -/
abbrev Cell := Nat × Key

/-- A view of the state: the value of each place. -/
abbrev Reader := Cell → Val

/-! ## Accessors (sec-bindingaccessors) -/

/-- The accessors of a binding, with the values of the each parts as arguments: `get` evaluates the binding expression, or
    calls the getter; `set` assigns it, or calls the setter: the assignments that it makes, or `none` when it throws. Any
    pair of functions is allowed: the JavaScript of a function binding is an argument of the model.
    (sec-bindingaccessors, bind.this.function) -/
structure Acc where
  get : Reader → List Nat → Val
  set : Reader → Val → List Nat → Option (List (Cell × Val))

/-- One step of a member chain: a fixed key, or `part i`, the i-th each part. (sec-bind-this) -/
inductive Step where
  | lit (k : Key)
  | part (i : Nat)
  deriving DecidableEq, Repr

/-- The key that a step denotes. -/
def Step.key (ps : List Nat) : Step → Key
  | .lit k => k
  | .part i => .n (ps.getD i 0)

/-- The read of a member chain with every member access optional: a nullish object, or one that is not an object of the
    model, gives `undefined`. (sec-bind-this, bind.this.nullish-object) -/
def readChain (rd : Reader) (ps : List Nat) : Val → List Step → Val
  | v, [] => v
  | .obj n, k :: ks => readChain rd ps (rd (n, k.key ps)) ks
  | _, _ :: _ => .undef

/-- The place that an assignment to a member chain writes: the property `last` of the object of the chain; none when
    that object is nullish, so that the assignment throws. (sec-bind-this) -/
def chainCell (rd : Reader) (ps : List Nat) (root : Nat) (init : List Step) (last : Step) : Option Cell :=
  match readChain rd ps (.obj root) init with
  | .obj n => some (n, last.key ps)
  | _ => none

/-- The value that is stored: deep state holds a component instance object as a state proxy; elements are not proxied.
    (sec-state-proxies, sec-bind-this) -/
def stored (deep : Bool) : Val → Val
  | .ref t => if deep && t.inst then .proxy t else .ref t
  | v => v

/-- The accessors of an assignment binding whose expression is the member chain `root.init….last`.
    (sec-bindingaccessors, sec-bind-this) -/
def chainAcc (deep : Bool) (root : Nat) (init : List Step) (last : Step) : Acc where
  get rd ps := readChain rd ps (.obj root) (init ++ [last])
  set rd v ps := (chainCell rd ps root init last).map (fun c => [(c, stored deep v)])

/-! ## Templates -/

/-- The variables of an each block for one item: the item's value and its index. (sec-each-block) -/
structure Part where
  val : Nat
  idx : Nat
  deriving DecidableEq, Repr

/-- A `bind:this` directive. `inst`: it is on a component. `up`: how many component elements lie between the directive and
    the component that contains it (0, or more in snippet content that components render). `refs`: its each parts, as the
    enclosing each block, counted from the innermost, and whether the index is meant. `tag`: the name under which the calls
    of a function binding are logged. (sec-bind-this) -/
structure Dir where
  acc : Acc
  inst : Bool
  up : Nat
  refs : List (Nat × Bool)
  tag : Option String

/-- The values of the each parts of a directive. (sec-bindthis step 2.a.ii) -/
def partsOf (refs : List (Nat × Bool)) (env : List Part) : List Nat :=
  refs.map (fun r => match env[r.1]? with
    | some p => if r.2 then p.idx else p.val
    | none => 0)

/-- A read that a script or an effect logs. -/
structure Look where
  label : String
  read : Reader → Val

/-- A `$effect` (`run`, with the teardown it returns), or an `onDestroy` callback (`tear` only). (sec-effects,
    sec-lifecycle) -/
structure UEff where
  run : Option Look
  tear : Option Look

/-- The instance script of a component: the reads of its evaluation, its `$effect.pre` callbacks and its effects.
    (bind.this.timing) -/
structure Script where
  init : List Look
  pre : List Look
  effs : List UEff

/-- Where the branches of a block come from: the value of a condition, key expression or tag (`{#if}`, `{#key}`,
    `svelte:element`), one branch or none; or a list (`{#each}`), one branch for each item.
    (sec-if-block, sec-key-block, sec-svelte-element, sec-each-block) -/
inductive Src where
  | sel (v : Nat)
  | each (v : Nat) (keyed : Bool)
  deriving DecidableEq, Repr

/-- A template: a list of siblings. An element with `bind:this` is `bind`; a component with it is `comp` followed by
    `bind`. (sec-markup) -/
inductive Tm where
  | nil
  | bind (d : Dir) (rest : Tm)
  | comp (s : Script) (kids rest : Tm)
  | block (src : Src) (kids rest : Tm)

/-- The values that the blocks depend on: selections and lists. They do not depend on the bound places. -/
structure Ctl where
  sel : Nat → Option Nat
  list : Nat → List Nat

/-- A branch that a block shows: its key, and the variables of its item for an each block. -/
structure Entry where
  key : Nat
  part : Option Part
  deriving DecidableEq, Repr

/-- The items of a list; the key is the item's value in a keyed block, and the index otherwise. (sec-each-block) -/
def eachEntries (keyed : Bool) : List Nat → Nat → List Entry
  | [], _ => []
  | v :: vs, i => ⟨if keyed then v else i, some ⟨v, i⟩⟩ :: eachEntries keyed vs (i + 1)

/-- The branches that a block shows. (sec-control-flow) -/
def Src.entries (c : Ctl) : Src → List Entry
  | .sel v => match c.sel v with
    | some k => [⟨k, none⟩]
    | none => []
  | .each v keyed => eachEntries keyed (c.list v) 0

/-- The each variables inside a branch. -/
def push (p : Option Part) (env : List Part) : List Part := p.toList ++ env

/-! ## Live content -/

/-- A BindThis that is set up: its target, its directive, the instance of the component that contains the directive, and
    the values of its parts (`current` of sec-bindthis). -/
structure BI where
  tgt : Tgt
  dir : Dir
  owner : Nat
  parts : List Nat

/-- The effect tree: a list of siblings. `bind` is the effect of a BindThis, `comp` the content and the effects of a
    component instance (which has no effect of its own), `block` a block effect whose children are its branches, `node` a
    branch effect. (sec-reactivity-effect-kinds, sec-bindthis) -/
inductive Live where
  | nil
  | bind (b : BI) (rest : Live)
  | comp (id : Nat) (s : Script) (kids rest : Live)
  | block (src : Src) (tm : Tm) (kids rest : Live)
  | node (key : Nat) (part : Option Part) (nid : Nat) (kids rest : Live)

/-- When a read is made: by the script, an `$effect.pre`, an `$effect`, or a teardown (of an `$effect` or `onDestroy`). -/
inductive Ph where
  | script
  | pre
  | effect
  | tear
  deriving DecidableEq, Repr

/-- An operation of a flush. `say`: a read by the component instance `c`; `shown`: the new content is in the document;
    `init`: the first run of a BindThis; `rerun`: a later run of its render effect, after its parts had the values `old`;
    `drop`: step 2.b of BindThis; `own`: the other teardown steps of a branch effect. (sec-bindthis, sec-destroyeffect) -/
inductive Op where
  | say (ph : Ph) (c : Nat) (l : Look)
  | shown
  | init (b : BI)
  | rerun (b : BI) (old : List Nat)
  | drop (b : BI)
  | own (nid : Nat)

/-! ## Destroying content (sec-destroyeffect, sec-bindthis step 2.b) -/

/-- The component instances whose effect is the branch with this content: those created directly in it. -/
def comps : Live → List Nat
  | .nil => []
  | .bind _ r => comps r
  | .comp i _ k r => i :: (comps k ++ comps r)
  | .block _ _ _ r => comps r
  | .node _ _ _ _ r => comps r

/-- The teardowns of the effects of a component instance, in creation order. -/
def tears (c : Nat) (s : Script) : List Op := s.effs.filterMap (fun e => e.tear.map (.say .tear c))

/-- DestroyEffectChildren with the teardowns of BindThis: the operations performed, and the BindThis effects whose null
    waits for the teardown of an ancestor, the last destroyed one first. A branch effect takes those of the components whose
    effect it is, and performs them before its other teardown steps; the others go on to its own ancestor.
    (sec-destroyeffect, sec-bindthis step 2.b, bind.this.destroy-timing) -/
def destroyF : Live → List Op × List BI
  | .nil => ([], [])
  | .bind b r => ((destroyF r).1, (destroyF r).2 ++ [b])
  | .comp i s k r => ((destroyF k).1 ++ tears i s ++ (destroyF r).1, (destroyF r).2 ++ (destroyF k).2)
  | .block _ _ k r => ((destroyF k).1 ++ (destroyF r).1, (destroyF r).2 ++ (destroyF k).2)
  | .node _ _ nid k r =>
    ((destroyF k).1 ++ ((destroyF k).2.filter (fun b => decide (b.owner ∈ comps k))).map .drop ++ [.own nid] ++ (destroyF r).1,
      (destroyF r).2 ++ (destroyF k).2.filter (fun b => !decide (b.owner ∈ comps k)))

/-- DestroyEffect of the outermost effect that is destroyed: it takes all the BindThis teardowns that are left.
    (sec-destroyeffect, bind.this.destroy-timing) -/
def destroyTop (nid : Nat) (kids : Live) : List Op :=
  (destroyF kids).1 ++ (destroyF kids).2.map .drop ++ [.own nid]

/-! ## Creating and updating content -/

/-- The result of creating or updating content: the content and the operations: `now` in the traversal of the flush
    (scripts, `$effect.pre`, destruction), `mid` in the traversal that follows because blocks changed the variables of
    items, `later` as user effects; and the next free number. (sec-processbatch) -/
structure Out where
  live : Live
  now : List Op
  mid : List Op
  later : List Op
  n : Nat

/-- The branch of an entry: kept (updated) or new. -/
structure Item where
  key : Nat
  part : Option Part
  nid : Nat
  fresh : Bool
  out : Out

/-- The branches of a block for its entries, in their order: the branch with the entry's key among `old`, or a new one.
    (sec-updatebranchslot, sec-each-block) -/
def assemble (f : Option Part → Nat → Out) (old : List Item) : List Entry → Nat → List Item × Nat
  | [], n => ([], n)
  | e :: es, n =>
    match old.find? (fun it => it.key == e.key) with
    | some it => (it :: (assemble f old es n).1, (assemble f old es n).2)
    | none =>
      (⟨e.key, e.part, n, true, f e.part (n + 1)⟩ :: (assemble f old es (f e.part (n + 1)).n).1,
        (assemble f old es (f e.part (n + 1)).n).2)

/-- The branch effects of a block. -/
def forest : List Item → Live
  | [] => .nil
  | it :: its => .node it.key it.part it.nid it.out.live (forest its)

/-- The operations of the traversal for a block: new branches are created, then the others are destroyed (`gone`), then the
    content of the kept ones is visited. (sec-updatebranchslot) -/
def nowOps (gone : List Op) (its : List Item) : List Op :=
  (its.filter (·.fresh)).flatMap (·.out.now) ++ gone ++ (its.filter (fun it => !it.fresh)).flatMap (·.out.now)

/-- The operations of the effects of a component: its `$effect` callbacks. -/
def runs (c : Nat) (s : Script) : List Op := s.effs.filterMap (fun e => e.run.map (.say .effect c))

/-- InstantiateFragment, with the operations it leads to. `owners`: the component instances around the content, innermost
    first; `env`: the variables of the each items around it. The script of a component and its `$effect.pre` callbacks run at
    once, before its template is instantiated; its `$effect` callbacks are created after the template.
    (sec-instantiatefragment, sec-instantiatecomponentelement, sec-bindthis step 2, bind.this.timing) -/
def create (c : Ctl) : Tm → List Nat → List Part → Nat → Out
  | .nil, _, _, n => ⟨.nil, [], [], [], n⟩
  | .bind d r, owners, env, n =>
    let b : BI := ⟨⟨n, d.inst⟩, d, owners.getD d.up 0, partsOf d.refs env⟩
    let o := create c r owners env (n + 1)
    ⟨.bind b o.live, o.now, o.mid, .init b :: o.later, o.n⟩
  | .comp s k r, owners, env, n =>
    let a := create c k (n :: owners) env (n + 1)
    let o := create c r owners env a.n
    ⟨.comp n s a.live o.live, (s.init.map (.say .script n) ++ s.pre.map (.say .pre n) ++ a.now) ++ o.now, a.mid ++ o.mid,
      (a.later ++ runs n s) ++ o.later, o.n⟩
  | .block src k r, owners, env, n =>
    let a := assemble (fun p m => create c k owners (push p env) m) [] (src.entries c) n
    let o := create c r owners env a.2
    ⟨.block src k (forest a.1) o.live, nowOps [] a.1 ++ o.now, a.1.flatMap (·.out.mid) ++ o.mid,
      a.1.flatMap (·.out.later) ++ o.later, o.n⟩

/-- An update of the content after the blocks' values changed: the new content with the operations, and, for the branches of a
    block, the kept ones with their new content. `ents` are the entries of the block that the branches belong to. A branch
    whose key has no entry is destroyed; the parts of a BindThis are computed again, and its render effect runs again if
    one of them changed. (sec-updatebranchslot, sec-bindthis step 2.a, bind.this.each) -/
def update (c : Ctl) : Live → List Entry → List Nat → List Part → Nat → Out × List Item
  | .nil, _, _, _, n => (⟨.nil, [], [], [], n⟩, [])
  | .bind b r, ents, owners, env, n =>
    let o := update c r ents owners env n
    let ps := partsOf b.dir.refs env
    (⟨.bind { b with parts := ps } o.1.live, o.1.now,
      (if ps = b.parts then [] else [.rerun { b with parts := ps } b.parts]) ++ o.1.mid, o.1.later, o.1.n⟩, o.2)
  | .comp i s k r, ents, owners, env, n =>
    let a := update c k [] (i :: owners) env n
    let o := update c r ents owners env a.1.n
    (⟨.comp i s a.1.live o.1.live, a.1.now ++ o.1.now, a.1.mid ++ o.1.mid, a.1.later ++ o.1.later, o.1.n⟩, o.2)
  | .block src tm k r, ents, owners, env, n =>
    let a := update c k (src.entries c) owners env n
    let its := assemble (fun p m => create c tm owners (push p env) m) a.2 (src.entries c) a.1.n
    let o := update c r ents owners env its.2
    (⟨.block src tm (forest its.1) o.1.live, nowOps a.1.now its.1 ++ o.1.now, its.1.flatMap (·.out.mid) ++ o.1.mid,
      its.1.flatMap (·.out.later) ++ o.1.later, o.1.n⟩, o.2)
  | .node key _ nid k r, ents, owners, env, n =>
    match ents.find? (fun e => e.key == key) with
    | some e =>
      let a := update c k [] owners (push e.part env) n
      let o := update c r ents owners env a.1.n
      (o.1, ⟨key, e.part, nid, false, a.1⟩ :: o.2)
    | none =>
      let o := update c r ents owners env n
      ({ o.1 with now := destroyTop nid k ++ o.1.now }, o.2)

/-! ## The state -/

/-- What the program can observe: the logged reads, and the calls of the setters. -/
inductive Ev where
  | read (ph : Ph) (label : String) (v : Val)
  | call (b : BI) (v : Val)

/-- The state: the current values, the teardown view (sec-teardown-view), what was logged, and whether an assignment threw
    (what follows is then not described). -/
structure World where
  cur : Reader
  view : Reader
  log : List Ev
  thrown : Bool

/-- An assignment to one place. -/
def put (rd : Reader) (w : Cell × Val) : Reader := fun c => if c = w.1 then w.2 else rd c

/-- Assignments in order. -/
def puts (rd : Reader) (ws : List (Cell × Val)) : Reader := ws.foldl put rd

/-- [[Set]] of the accessors of `b` with the values `ps` of its parts, called by code that reads the view `rd`. The writes of
    user effects and teardowns are visible to the teardown view (`all`), those of the traversal are not, except at places that
    are not reactive (`raw`). (sec-bindingaccessors, reactivity.effect.teardown-previous-values,
    reactivity.effect.teardown-own-writes) -/
def assign (raw : Cell → Bool) (all : Bool) (rd : Reader) (b : BI) (ps : List Nat) (v : Val) (w : World) : World :=
  match b.dir.acc.set rd v ps with
  | none => { w with log := w.log ++ [.call b v], thrown := true }
  | some ws => { w with
      cur := puts w.cur ws
      view := puts w.view (ws.filter (fun x => all || raw x.1))
      log := w.log ++ [.call b v] }

/-- Whether [[Get]] of the accessors of `b` with the values `ps` of its parts gives a reference to its target. -/
def holds (rd : Reader) (b : BI) (ps : List Nat) : Bool := refersTo (b.dir.acc.get rd ps) b.tgt

/-- The render effect of BindThis (sec-bindthis step 2.a.iii): the target is assigned at the current place unless the bound
    value refers to it; then null is assigned at the previous place if that one still refers to it. -/
def bindRun (raw : Cell → Bool) (all : Bool) (b : BI) (prev : Option (List Nat)) (w : World) : World :=
  if holds w.cur b b.parts then w else
  let w1 := assign raw all w.cur b b.parts (.ref b.tgt) w
  match prev with
  | none => w1
  | some q => if holds w.cur b q then assign raw all w1.cur b q .null w1 else w1

/-- Step 2.b of BindThis: null is assigned if the bound value, read through the teardown view, still refers to the target.
    (sec-bindthis, bind.this.destroy) -/
def bindDrop (raw : Cell → Bool) (b : BI) (w : World) : World :=
  if holds w.view b b.parts then assign raw true w.view b b.parts .null w else w

/-- An operation on the state. Teardowns read the teardown view, the others the current values. -/
def exec (raw : Cell → Bool) (w : World) : Op → World
  | .say ph _ l => { w with log := w.log ++ [.read ph l.label (l.read (if ph = .tear then w.view else w.cur))] }
  | .shown | .own _ => w
  | .init b => bindRun raw true b none w
  | .rerun b old => bindRun raw false b (some old) w
  | .drop b => bindDrop raw b w

/-- Operations in order. -/
def execs (raw : Cell → Bool) (ops : List Op) (w : World) : World := ops.foldl (exec raw) w

/-! ## Pages -/

/-- A page: the content of the root effect, the next free number, and the state. -/
structure Page where
  live : Live
  n : Nat
  w : World

/-- The operations of a flush, in order. (sec-processbatch) -/
def Out.ops (o : Out) : List Op := o.now ++ [.shown] ++ o.mid ++ o.later

/-- The end of a flush: the teardown view is dropped, so teardowns outside a flush read the current values.
    (reactivity.effect.teardown-current-values-outside-flush) -/
def settle (w : World) : World := { w with view := w.cur }

/-- The first render of the component with the script `s` and the template `tm`. (sec-term-mount) -/
def mount (raw : Cell → Bool) (s : Script) (tm : Tm) (c : Ctl) (rd : Reader) : Page :=
  let o := create c (.comp s tm .nil) [] [] 1
  ⟨o.live, o.n, settle (execs raw o.ops ⟨rd, rd, [], false⟩)⟩

/-- The program makes the assignments `ws`, and the blocks' values become `c`; then the batch is flushed. (batch.coalesce) -/
def Page.step (raw : Cell → Bool) (p : Page) (ws : List (Cell × Val)) (c : Ctl) : Page :=
  let o := (update c p.live [] [] [] p.n).1
  let w := { p.w with cur := puts p.w.cur ws, view := puts p.w.view (ws.filter (fun x => raw x.1)) }
  ⟨o.live, o.n, settle (execs raw o.ops w)⟩

/-- The component is unmounted: the root effect 0 is destroyed. (sec-term-unmount) -/
def Page.unmount (raw : Cell → Bool) (p : Page) : World :=
  execs raw (destroyTop 0 p.live) (settle p.w)

end SvelteRender.Pkg11Bindings08
