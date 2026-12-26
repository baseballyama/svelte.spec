/-
  Annex D.6 (SvelteRender), package 15-components-08: the lifecycle callbacks that the statements of the
  scripts register (sec-lifecycle), with the document that they observe and the state of each instance.

  The model starts from what a component is written as: a script with `$state` declarations, props,
  `onMount`, `onDestroy` and `$effect` calls, and a template with component elements, elements with
  actions and attachments, and `{#if}` blocks on the state of the instance, nested in any way. The
  callbacks read and write the state of their instance. The machine has a document, one source for each
  variable of each instance, and the tree of the blocks and user effects:

  * InstantiateComponent (sec-instantiatecomponent) and `mount` (sec-mount): `instE`, `mount`;
  * the block effects of a flush, and the eager re-run of the blocks that a user effect invalidates
    (sec-processbatch, sec-runeagerblocks): `passE`; the user effects (sec-runusereffects): `runUser`,
    `round`; the rounds of a flush until nothing is dirty: `flush`;
  * DestroyEffect (sec-destroyeffect), which removes the DOM nodes first: `destroy`; `unmount` (sec-unmount)
    and the end of outros (sec-pauseeffect): `unmount`, `finish`.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.ComponentsTree

namespace SvelteRender.Pkg15Components08

open SvelteRender.Comp (Path)

/-! ## Programs -/

/-- What a callback does with the variables of its instance: `read i` logs the variable `i`, `write i v` is
    `xi = v`, `inc i` is `xi += 1` (sec-get, sec-set). -/
inductive Op where
  | read (i : Nat)
  | write (i v : Nat)
  | inc (i : Nat)

/-- What a callback returns: nothing, a number, a promise (the callback is an async function), or a function
    (for an action, an object whose `destroy` is a function) (lifecycle.onmount.cleanup). -/
inductive Ret where
  | undefined
  | number
  | promise
  | func
deriving DecidableEq

/-- IsCallable of the returned value (sec-onmount step 4.b). -/
def Ret.callable : Ret → Bool
  | .func => true
  | _ => false

/-- The user effects: those of `onMount`, `onDestroy` and `$effect` calls, of actions and of attachments.
    See sec-createusereffect. -/
inductive Kind where
  | onMount
  | onDestroy
  | effect
  | action
  | attach
deriving DecidableEq

/-- Whether the reads of the callback are tracked: `onMount`, `onDestroy` and actions call it by Untrack
    (sec-onmount step 4.a, sec-applyaction). -/
def Kind.tracked : Kind → Bool
  | .effect | .attach => true
  | _ => false

/-- A user effect as it is written: what registers it, what the callback does, and what it returns.
    See sec-createusereffect. -/
structure Decl where
  kind : Kind
  body : List Op
  ret : Ret

/-- A statement of an instance script. `state v` declares the next variable with `$state(v)`, `prop k`
    declares it by `let { pk } = $props()`; `now ops` runs during the initialization; the others register a
    callback. `onDestroy(fn)` is `onMount(() => fn)` (sec-ondestroy step 3), see `Stmt.decl`. -/
inductive Stmt where
  | state (v : Nat)
  | prop (k : Nat)
  | now (ops : List Op)
  | onMount (body : List Op) (ret : Ret)
  | onDestroy
  | effect (body : List Op) (ret : Ret)

/-- `{@attach}` (`attach`) or `use:` on an element. See sec-applyaction, sec-attach-tag. -/
structure Dir where
  attach : Bool
  body : List Op
  ret : Ret

/-- A node of a template:
    * `comp props script body`: a component element with constant props; two elements of the same component
      have the same `script` and `body`;
    * `el fade dirs`: an element with actions and attachments, and with a local outro transition if `fade`;
    * `iff i thens elses`: `{#if xi}thens{:else}elses{/if}` on a variable of the instance.
    See sec-instantiatefragment. -/
inductive Tmpl where
  | comp (props : List Nat) (script : List Stmt) (body : List Tmpl)
  | el (fade : Bool) (dirs : List Dir)
  | iff (i : Nat) (thens elses : List Tmpl)

/-- The user effect that a statement registers (sec-onmount, sec-ondestroy, sec-createusereffect). -/
def Stmt.decl : Stmt → Option Decl
  | .onMount b r => some ⟨.onMount, b, r⟩
  | .onDestroy => some ⟨.onDestroy, [], .func⟩
  | .effect b r => some ⟨.effect, b, r⟩
  | _ => none

/-- The user effect of an action or an attachment (sec-applyaction, sec-attach-tag). -/
def Dir.decl (d : Dir) : Decl := ⟨if d.attach then .attach else .action, d.body, d.ret⟩

mutual
/-- Whether the content of a removable unit has an outro of its own: a local transition of an element that is
    in no nested block, also in a child component (sec-transitionsof). -/
def fades : Tmpl → Bool
  | .comp _ _ b => fadesL b
  | .el f _ => f
  | .iff _ _ _ => false

/-- `fades` of the nodes of a fragment. See sec-transitionsof. -/
def fadesL : List Tmpl → Bool
  | [] => false
  | t :: ts => fades t || fadesL ts
end

/-! ## The state -/

/-- The scope of code: the node that stands for its instance, and the sources of the variables that the
    instance has declared, in order. See sec-component-structure-runtime. -/
structure Env where
  inst : Nat
  vars : List Nat

/-- A user effect: that of statement `r` of the instance whose node is `n`, or of directive `r` of the
    element `n`. See sec-createusereffect. -/
structure Key where
  n : Nat
  r : Nat
deriving DecidableEq

/-- What has been created: a component instance with its props and script, or an element with its
    directives. See sec-instantiatecomponent. -/
inductive What where
  | inst (props : List Nat) (script : List Stmt)
  | el (dirs : List Dir)

/-- A node that has been created: the marker at the start of the content of an instance, or an element. Its
    number is its position in the list of all created nodes; `path` is its place in the template.
    See sec-instantiatecomponent. -/
structure Made where
  path : Path
  env : Env
  what : What

/-- Whether the node is the marker of an instance. See sec-instantiatecomponent. -/
def Made.isInst (m : Made) : Bool :=
  match m.what with
  | .inst _ _ => true
  | .el _ => false

/-- The user effect that statement or directive `r` of the node registers. See sec-createusereffect. -/
def Made.wants (m : Made) (r : Nat) : Option Decl :=
  match m.what with
  | .inst _ script => script[r]?.bind Stmt.decl
  | .el dirs => dirs[r]?.map Dir.decl

/-- The events:
    * `ready n`: the initialization of the instance, or the creation of the element, has ended
      (sec-instantiatecomponent step 5);
    * `run k conn`: the function of the user effect `k` runs; for `onMount`, `$effect`, actions and
      attachments that is the callback, for `onDestroy` it runs no user code (sec-ondestroy step 3);
    * `clean k conn`: its teardown runs: the function that the callback returned, or the `onDestroy`
      callback.
      What user code can see of the document at that time is `conn`: for `run`, whether all DOM nodes of the
      instance are in the document (`St.whole`); for `clean`, whether any of them still is (`St.partly`);
    * `decl n i v`, `val n i v`, `wrote n i v`: code of the instance `n` declares, reads, writes its variable
      `i`, with the value `v`. -/
inductive Ev where
  | ready (n : Nat)
  | run (k : Key) (conn : Bool)
  | clean (k : Key) (conn : Bool)
  | decl (n i v : Nat)
  | val (n i v : Nat)
  | wrote (n i v : Nat)
deriving DecidableEq

/-- The changing fields of a user effect (sec-reactivity-effect-records): [[HasRun]], the dependencies with
    the versions that were read, and whether [[Teardown]] is a function. -/
structure Dyn where
  ran : Bool := false
  deps : List (Nat × Nat) := []
  td : Bool := false

/-- The state: the nodes in the document, all nodes that have been created, the sources (value and version),
    the user effects and the log. See sec-reactivity-effect-records. -/
structure St where
  doc : List Nat := []
  made : List Made := []
  srcs : List (Nat × Nat) := []
  dyn : Key → Dyn := fun _ => {}
  log : List Ev := []

/-- A user effect in the tree, with its closure. See sec-createusereffect. -/
structure User where
  key : Key
  decl : Decl
  env : Env

/-- The effect of an `{#if}` block: the variable, the scope and the place of the block, and its branches
    (0 is the `then` branch). See sec-createbranchslot. -/
structure Blk where
  i : Nat
  env : Env
  path : Path
  thens : List Tmpl
  elses : List Tmpl

mutual
/-- The effect tree: user effects and blocks. `block b key subs`: `key` is the selected branch.
    See sec-reactivity-effect-records. -/
inductive Eff where
  | user (u : User)
  | block (b : Blk) (key : Nat) (subs : List Sub)

/-- A branch of a block or a mounted tree: whether its nodes have been inserted (`shown`; a branch that a user
    effect selects is created offscreen, sec-runeagerblocks), whether it plays its outro (`inert`), whether its
    content has an outro (`fade`), its own nodes, without those of nested blocks, and its effects. -/
inductive Sub where
  | mk (k : Nat) (shown inert fade : Bool) (ns : List Nat) (kids : List Eff)
end

/-- An event is appended to the log. See component.mount.effects-deferred. -/
def St.put (s : St) (e : Ev) : St := { s with log := s.log ++ [e] }

/-- The value of a source. See sec-set. -/
def St.val (s : St) (a : Nat) : Nat := (s.srcs[a]?.getD (0, 0)).1

/-- The version of a source. See sec-set. -/
def St.ver (s : St) (a : Nat) : Nat := (s.srcs[a]?.getD (0, 0)).2

/-! ## Callbacks -/

/-- Set (sec-set) of the variable `i`: a new value gives the source a new version. -/
def write (e : Env) (i v : Nat) (s : St) : St :=
  match e.vars[i]? with
  | none => s
  | some a =>
    if s.val a = v then s.put (.wrote e.inst i v)
    else { s with srcs := s.srcs.set a (v, s.ver a + 1) }.put (.wrote e.inst i v)

/-- One operation of a callback. See component.instance.independent. -/
def runOp (e : Env) (s : St) : Op → St
  | .read i => match e.vars[i]? with
    | none => s
    | some a => s.put (.val e.inst i (s.val a))
  | .write i v => write e i v s
  | .inc i => match e.vars[i]? with
    | none => s
    | some a => write e i (s.val a + 1) s

/-- The operations of a callback, in order. See component.instance.independent. -/
def runOps (e : Env) (ops : List Op) (s : St) : St := ops.foldl (runOp e) s

/-- The sources that the operations read (sec-get). -/
def reads (e : Env) (ops : List Op) : List Nat :=
  ops.filterMap fun
    | .read i | .inc i => e.vars[i]?
    | .write _ _ => none

/-- Whether the node is in the document. See lifecycle.onmount.timing. -/
def St.has (s : St) (n : Nat) : Bool := decide (n ∈ s.doc)

/-- Whether the node `i` is an element that is written in the template of the instance `n`, in a block or not.
    See sec-component-structure-runtime. -/
def owns (M : List Made) (n i : Nat) : Bool :=
  match M[i]? with
  | some m => !m.isInst && m.env.inst == n
  | none => false

/-- Whether this element is in no block: its place is that of the instance and one more number.
    See sec-instantiatefragment. -/
def direct (M : List Made) (n i : Nat) : Bool :=
  owns M n i && match M[n]?, M[i]? with
    | some a, some m => a.isInst && m.path.length == a.path.length + 1
    | _, _ => false

/-- Whether the node `n` is in the document and, if it is the marker of an instance, every element of the
    template of this instance that is in no block (lifecycle.onmount.timing). -/
def St.whole (s : St) (n : Nat) : Bool :=
  s.has n && (List.range s.made.length).all fun i => !direct s.made n i || s.has i

/-- Whether the node `n` is in the document or, if it is the marker of an instance, any element of the template of
    this instance, also in a block (lifecycle.ondestroy.after-removal). -/
def St.partly (s : St) (n : Nat) : Bool := s.has n || s.doc.any (owns s.made n)

/-- RunTeardown (sec-runteardown): [[Teardown]] is cleared and called. -/
def teardown (s : St) (u : User) : St :=
  if (s.dyn u.key).td then
    { s with dyn := fun k => if k = u.key then { s.dyn k with td := false } else s.dyn k }.put
      (.clean u.key (s.partly u.key.n))
  else s

/-- RunEffect (sec-runeffect) of a user effect: its teardown, then its callback. If the callback is tracked,
    the sources that it reads become dependencies, with the versions from before its writes, so that an effect
    that writes what it reads runs again (reactivity.set.self-invalidation). A returned function becomes the
    teardown, any other value is ignored. -/
def runUser (u : User) (s : St) : St :=
  let s1 := teardown s u
  let d : Dyn := {
    ran := true
    deps := if u.decl.kind.tracked then (reads u.env u.decl.body).map fun a => (a, s1.ver a) else []
    td := u.decl.ret.callable }
  runOps u.env u.decl.body ({ s1 with dyn := fun k => if k = u.key then d else s1.dyn k }.put
    (.run u.key (s1.whole u.key.n)))

/-- IsDirty (sec-isdirty) of a user effect: it has not run, or a dependency has a new version. -/
def dirty (s : St) (u : User) : Bool :=
  !(s.dyn u.key).ran || (s.dyn u.key).deps.any fun d => s.ver d.1 != d.2

/-! ## Creation -/

/-- What the creation of nodes gives: the nodes of the fragment, without those in nested blocks, and the
    effects. See sec-instantiatefragment. -/
structure Frag where
  ns : List Nat := []
  effs : List Eff := []

/-- The declaration of a variable: a new source. See sec-component-structure-runtime. -/
def declare (e : Env) (v : Nat) (s : St) : Env × St :=
  (⟨e.inst, e.vars ++ [s.srcs.length]⟩,
    { s with srcs := s.srcs ++ [(v, 0)] }.put (.decl e.inst e.vars.length v))

/-- The instance script from statement `r` (sec-instantiatecomponent step 4.a): the scope at its end, and the
    list [[DeferredEffects]] of the user effects that its statements register, with their numbers. -/
def runScript (props : List Nat) : Nat → List Stmt → Env → List (Nat × Decl) → St →
    Env × List (Nat × Decl) × St
  | _, [], e, ds, s => (e, ds, s)
  | r, x :: xs, e, ds, s =>
    match x with
    | .state v => let y := declare e v s; runScript props (r + 1) xs y.1 ds y.2
    | .prop k => let y := declare e (props.getD k 0) s; runScript props (r + 1) xs y.1 ds y.2
    | .now ops => runScript props (r + 1) xs e ds (runOps e ops s)
    | .onMount b t => runScript props (r + 1) xs e (ds ++ [(r, ⟨.onMount, b, t⟩)]) s
    | .onDestroy => runScript props (r + 1) xs e (ds ++ [(r, ⟨.onDestroy, [], .func⟩)]) s
    | .effect b t => runScript props (r + 1) xs e (ds ++ [(r, ⟨.effect, b, t⟩)]) s

/-- CreateEffect(user, f) for each of the deferred functions, in order (sec-instantiatecomponent step 4.c). -/
def deferred (n : Nat) (e : Env) (ds : List (Nat × Decl)) : List Eff :=
  ds.map fun d => .user ⟨⟨n, d.1⟩, d.2, e⟩

/-- The user effects of the directives of the element `n`, from number `r`. See sec-applyaction, sec-attach-tag. -/
def dirEffs (n : Nat) (e : Env) : Nat → List Dir → List Eff
  | _, [] => []
  | r, d :: ds => .user ⟨⟨n, r⟩, d.decl, e⟩ :: dirEffs n e (r + 1) ds

/-- The branch that the condition of a block selects: 0 if the variable is truthy, otherwise 1. See sec-set. -/
def sel (i : Nat) (e : Env) (s : St) : Nat :=
  match e.vars[i]? with
  | none => 1
  | some a => if s.val a = 0 then 1 else 0

mutual
/-- InstantiateFragment (sec-instantiatefragment) for the node `t` at the place `p` of the template, in the
    scope `e`. For a component element, InstantiateComponent: the script, the template, and then the deferred
    effects. The nodes are not in the document yet. -/
def instE (e : Env) (p : Path) : Tmpl → St → Frag × St
  | .comp props script body, s =>
    let n := s.made.length
    let x := runScript props 0 script ⟨n, []⟩ [] s
    let y : Frag × St := instL x.1 p 0 body { x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst props script⟩] }
    (⟨n :: y.1.ns, y.1.effs ++ deferred n x.1 x.2.1⟩, y.2.put (.ready n))
  | .el _ dirs, s =>
    let n := s.made.length
    (⟨[n], dirEffs n e 0 dirs⟩, { s with made := s.made ++ [(⟨p, e, .el dirs⟩ : Made)] }.put (.ready n))
  | .iff i thens elses, s =>
    let k := sel i e s
    let y : Frag × St := if k = 0 then instL e (p ++ [0]) 0 thens s else instL e (p ++ [1]) 0 elses s
    (⟨[], [.block ⟨i, e, p, thens, elses⟩ k
      [.mk k true false (fadesL (if k = 0 then thens else elses)) y.1.ns y.1.effs]]⟩, y.2)

/-- The nodes of a fragment from position `j`, in order. See sec-instantiatefragment. -/
def instL (e : Env) (p : Path) : Nat → List Tmpl → St → Frag × St
  | _, [], s => ({}, s)
  | j, t :: ts, s =>
    let x := instE e (p ++ [j]) t s
    let y := instL e p (j + 1) ts x.2
    (⟨x.1.ns ++ y.1.ns, x.1.effs ++ y.1.effs⟩, y.2)
end

/-! ## The nodes and the user effects of the tree -/

mutual
/-- The nodes below an effect with a flag: whether they are in the document, if `v` says so for the branch
    that contains the effect. See sec-destroyeffect. -/
def nodesE (v : Bool) : Eff → List (Nat × Bool)
  | .user _ => []
  | .block _ _ subs => nodesSL v subs

/-- `nodesE` of a list of effects. See sec-destroyeffect. -/
def nodesEL (v : Bool) : List Eff → List (Nat × Bool)
  | [] => []
  | e :: es => nodesE v e ++ nodesEL v es

/-- The nodes of a branch, with those of nested blocks. See sec-destroyeffect. -/
def nodesS (v : Bool) : Sub → List (Nat × Bool)
  | .mk _ sh _ _ ns kids => ns.map (·, v && sh) ++ nodesEL (v && sh) kids

/-- `nodesS` of a list of branches. See sec-destroyeffect. -/
def nodesSL (v : Bool) : List Sub → List (Nat × Bool)
  | [] => []
  | x :: xs => nodesS v x ++ nodesSL v xs
end

mutual
/-- The user effects below an effect, in tree order. See sec-destroyeffectchildren. -/
def usersE : Eff → List User
  | .user u => [u]
  | .block _ _ subs => usersSL subs

/-- `usersE` of a list of effects. See sec-destroyeffectchildren. -/
def usersEL : List Eff → List User
  | [] => []
  | e :: es => usersE e ++ usersEL es

/-- The user effects in a branch. See sec-destroyeffectchildren. -/
def usersS : Sub → List User
  | .mk _ _ _ _ _ kids => usersEL kids

/-- `usersS` of a list of branches. See sec-destroyeffectchildren. -/
def usersSL : List Sub → List User
  | [] => []
  | x :: xs => usersS x ++ usersSL xs
end

mutual
/-- The user effects that a traversal collects (sec-traverseeffecttree): not those in a branch that plays its
    outro or that its block has deselected. -/
def activeE : Eff → List User
  | .user u => [u]
  | .block _ key subs => activeSL (some key) subs

/-- `activeE` of a list of effects. See sec-traverseeffecttree. -/
def activeEL : List Eff → List User
  | [] => []
  | e :: es => activeE e ++ activeEL es

/-- `activeE` of a branch of a block that has selected `key`, or of a mounted tree (`none`).
    See sec-traverseeffecttree. -/
def activeS (key : Option Nat) : Sub → List User
  | .mk k _ inert _ _ kids => if inert || key.any (· != k) then [] else activeEL kids

/-- `activeS` of a list of branches. See sec-traverseeffecttree. -/
def activeSL (key : Option Nat) : List Sub → List User
  | [] => []
  | x :: xs => activeS key x ++ activeSL key xs
end

/-! ## Updates and destruction -/

/-- The nodes of the branch that are in the document. See lifecycle.onmount.timing. -/
def visible (ns : List (Nat × Bool)) : List Nat := (ns.filter (·.2)).map (·.1)

/-- DestroyEffect (sec-destroyeffect) of a branch or of the root of a mounted tree: step 1 removes its DOM
    nodes, with those of all blocks in it, and then the teardowns run in tree order
    (sec-destroyeffectchildren). -/
def destroy (x : Sub) (s : St) : St :=
  (usersS x).foldl teardown { s with doc := s.doc.filter fun n => !((nodesS true x).map (·.1)).contains n }

/-- What a pass over the blocks is for:
    * `flush`: the traversal of a flush (sec-traverseeffecttree) and the commit actions of its batch: the
      blocks select their branches, and the document changes (the commit actions are performed in tree order,
      sec-processbatch step 8 has them in the order in which they were recorded);
    * `eager`: the re-run of the blocks that a user effect has invalidated (sec-runeagerblocks): branches are
      selected and created, but the document does not change;
    * `finish`: the outros that play have ended. -/
inductive Mode where
  | flush
  | eager
  | finish
deriving DecidableEq

/-- The key of a branch. See sec-createbranchslot. -/
def Sub.key : Sub → Nat
  | .mk k _ _ _ _ _ => k

/-- A new branch `k` of the block (sec-updatebranchslot step 3). In a flush its nodes are inserted at once. -/
def newSub (m : Mode) (b : Blk) (k : Nat) (s : St) : List Sub × St :=
  let y := instL b.env (b.path ++ [k]) 0 (if k = 0 then b.thens else b.elses) s
  let x := Sub.mk k (m = .flush) false (fadesL (if k = 0 then b.thens else b.elses)) y.1.ns y.1.effs
  ([x], if m = .flush then { y.2 with doc := y.2.doc ++ visible (nodesS true x) } else y.2)

mutual
/-- UpdateBranchSlot (sec-updatebranchslot) for the blocks at and below an effect. A block creates the selected
    branch if it does not exist, then its other branches are destroyed or play their outros. -/
def passE (m : Mode) : Eff → St → Eff × St
  | .user u, s => (.user u, s)
  | .block b key subs, s =>
    let k := if m = .finish then key else sel b.i b.env s
    let c := if m = .finish ∨ subs.any (·.key = k) then ([], s) else newSub m b k s
    let r := passSL m k subs c.2
    (.block b k (r.1 ++ c.1), r.2)

/-- `passE` of a list of effects, in tree order. See sec-updatebranchslot. -/
def passEL (m : Mode) : List Eff → St → List Eff × St
  | [], s => ([], s)
  | e :: es, s =>
    let x := passE m e s
    let y := passEL m es x.2
    (x.1 :: y.1, y.2)

/-- An existing branch of a block whose selected key is `key`. In a flush: the selected branch is inserted if
    it is offscreen and resumed if it plays its outro; another branch starts its outro if it has one, and is
    destroyed otherwise. When the outros end, the branches that play them are destroyed.
    See sec-updatebranchslot. -/
def passS (m : Mode) (key : Nat) : Sub → St → List Sub × St
  | .mk k sh inert fade ns kids, s =>
    match m with
    | .flush =>
      if k = key then
        let s1 := if sh then s else { s with doc := s.doc ++ visible (nodesS true (.mk k true false fade ns kids)) }
        let y := passEL .flush kids s1
        ([.mk k true false fade ns y.1], y.2)
      else if fade && sh then ([.mk k sh true fade ns kids], s)
      else ([], destroy (.mk k sh inert fade ns kids) s)
    | .eager =>
      if inert || k != key then ([.mk k sh inert fade ns kids], s)
      else
        let y := passEL .eager kids s
        ([.mk k sh inert fade ns y.1], y.2)
    | .finish =>
      if inert then ([], destroy (.mk k sh inert fade ns kids) s)
      else
        let y := passEL .finish kids s
        ([.mk k sh inert fade ns y.1], y.2)

/-- `passS` of the branches of a block. See sec-updatebranchslot. -/
def passSL (m : Mode) (key : Nat) : List Sub → St → List Sub × St
  | [], s => ([], s)
  | x :: xs, s =>
    let y := passS m key x s
    let z := passSL m key xs y.2
    (y.1 ++ z.1, z.2)
end

/-- A pass over the mounted trees. A tree that plays its outro is not entered. See sec-updatebranchslot. -/
def passR (m : Mode) : List Sub → St → List Sub × St
  | [], s => ([], s)
  | .mk k sh inert fade ns kids :: xs, s =>
    let y : List Sub × St :=
      if inert then
        if m = .finish then ([], destroy (.mk k sh inert fade ns kids) s)
        else ([.mk k sh inert fade ns kids], s)
      else
        let y := passEL m kids s
        ([.mk k sh inert fade ns y.1], y.2)
    let z := passR m xs y.2
    (y.1 ++ z.1, z.2)

/-! ## The operations of a page -/

/-- The page: the state, the mounted trees, and the number of `mount` calls. See sec-reactivity-effect-records. -/
structure World where
  s : St := {}
  roots : List Sub := []
  count : Nat := 0

/-- The user effects that a traversal of the page collects. See sec-traverseeffecttree. -/
def World.active (w : World) : List User := activeSL none w.roots

/-- A pass over the page. See sec-updatebranchslot. -/
def World.pass (w : World) (m : Mode) : World :=
  let y := passR m w.roots w.s
  { w with s := y.2, roots := y.1 }

/-- One step of RunUserEffects (sec-runusereffects): the user effect `u` that has been collected runs if it is
    dirty and has not been destroyed, deselected or paused since; then RunEagerBlocks. -/
def runOne (w : World) (u : User) : World :=
  if w.active.any (·.key = u.key) && dirty w.s u then ({ w with s := runUser u w.s } : World).pass .eager
  else w

/-- One batch of a flush (sec-processbatch): the traversal, and then the dirty user effects that it has
    collected. `none` if there is none, and with it the state after the traversal: the flush ends. -/
def round (w : World) : World × Bool :=
  let w1 := w.pass .flush
  let us := w1.active.filter (dirty w1.s)
  if us.isEmpty then (w1, true) else (us.foldl runOne w1, false)

/-- A flush (sec-flushbatch) with at most `n` batches; `none` stands for the error
    `effect_update_depth_exceeded` (batch.depth-limit). -/
def flush : Nat → World → Option World
  | 0, _ => none
  | n + 1, w => let r := round w; if r.2 then some r.1 else flush n r.1

/-- `mount` (sec-mount) of a component with constant props. The content is created and inserted. -/
def mount (w : World) (props : List Nat) (script : List Stmt) (body : List Tmpl) : World :=
  let y := instE ⟨0, []⟩ [w.count] (.comp props script body) w.s
  let x := Sub.mk w.count true false (fadesL body) y.1.ns y.1.effs
  { s := { y.2 with doc := y.2.doc ++ visible (nodesS true x) }, roots := w.roots ++ [x], count := w.count + 1 }

/-- The tree of the `k`-th `mount` call is unmounted: with `outro`, a tree whose content has an outro plays it
    and is destroyed when it ends; otherwise it is destroyed at once. A tree that is already unmounted is left
    alone (sec-unmount). -/
def unmountR (k : Nat) (outro : Bool) : List Sub → St → List Sub × St
  | [], s => ([], s)
  | .mk k' sh inert fade ns kids :: xs, s =>
    let y : List Sub × St :=
      if inert || k' != k then ([.mk k' sh inert fade ns kids], s)
      else if outro && fade then ([.mk k' sh true fade ns kids], s)
      else ([], destroy (.mk k' sh inert fade ns kids) s)
    let z := unmountR k outro xs y.2
    (y.1 ++ z.1, z.2)

/-- `unmount(exports, { outro })` for the `k`-th `mount` call (sec-unmount). -/
def unmount (w : World) (k : Nat) (outro : Bool) : World :=
  let y := unmountR k outro w.roots w.s
  { w with s := y.2, roots := y.1 }

/-- An event handler of the instance `n` runs `ops`. See sec-component-mount. -/
def act (w : World) (n : Nat) (ops : List Op) : World :=
  match w.s.made[n]? with
  | some m => if m.isInst then { w with s := runOps m.env ops w.s } else w
  | none => w

/-- What happens to a page, in any order: `mount`, `unmount`, an event handler of an instance, a flush, and the
    end of the outros that play. See sec-component-mount. -/
inductive Event where
  | mount (props : List Nat) (script : List Stmt) (body : List Tmpl)
  | unmount (k : Nat) (outro : Bool)
  | act (n : Nat) (ops : List Op)
  | flush
  | finish

/-- One event. A flush has at most `limit` batches. See sec-component-mount. -/
def stepW (limit : Nat) (w : World) : Event → Option World
  | .mount ps ss b => some (mount w ps ss b)
  | .unmount k o => some (unmount w k o)
  | .act n ops => some (act w n ops)
  | .flush => flush limit w
  | .finish => some (w.pass .finish)

/-- `Later limit w w'`: some sequence of events leads from the page `w` to `w'`. See sec-component-mount. -/
inductive Later (limit : Nat) (w : World) : World → Prop where
  | refl : Later limit w w
  | step {w1 w2 : World} (ev : Event) : Later limit w w1 → stepW limit w1 ev = some w2 → Later limit w w2

/-- The pages that some sequence of events reaches from the empty page. See sec-component-mount. -/
def Reach (limit : Nat) (w : World) : Prop := Later limit {} w

/-! ## What the theorems speak about -/

/-- How often the callback of the user effect `k` has run. See lifecycle.onmount.untracked. -/
def runs (l : List Ev) (k : Key) : Nat :=
  l.countP fun | .run k' _ => k' = k | _ => false

/-- How often the teardown of the user effect `k` has run: the function that the callback returned, or the
    `onDestroy` callback. See lifecycle.onmount.untracked. -/
def cleans (l : List Ev) (k : Key) : Nat :=
  l.countP fun | .clean k' _ => k' = k | _ => false

/-- The values that the code of the instance `n` has given to its variable `i`, from the declaration on.
    See sec-set. -/
def hist (l : List Ev) (n i : Nat) : List Nat :=
  l.filterMap fun
    | .decl n' i' v | .wrote n' i' v => if n' = n ∧ i' = i then some v else none
    | _ => none

/-- The initial values of the variables that a script declares, in order. See sec-component-structure-runtime. -/
def inits (props : List Nat) : List Stmt → List Nat
  | [] => []
  | .state v :: ss => v :: inits props ss
  | .prop k :: ss => props.getD k 0 :: inits props ss
  | _ :: ss => inits props ss

mutual
/-- The nodes in the branches that play their outros. See sec-pauseeffect. -/
def leavingE : Eff → List Nat
  | .user _ => []
  | .block _ _ subs => leavingSL subs

/-- `leavingE` of a list of effects. See sec-pauseeffect. -/
def leavingEL : List Eff → List Nat
  | [] => []
  | e :: es => leavingE e ++ leavingEL es

/-- `leavingE` of a branch. See sec-pauseeffect. -/
def leavingS : Sub → List Nat
  | .mk _ sh inert _ ns kids => if inert then (nodesS true (.mk 0 sh inert false ns kids)).map (·.1) else leavingEL kids

/-- `leavingS` of a list of branches. See sec-pauseeffect. -/
def leavingSL : List Sub → List Nat
  | [] => []
  | x :: xs => leavingS x ++ leavingSL xs
end

/-- The instances and elements that are in the document only until an outro ends. See sec-pauseeffect. -/
def World.leaving (w : World) : List Nat := leavingSL w.roots

end SvelteRender.Pkg15Components08
