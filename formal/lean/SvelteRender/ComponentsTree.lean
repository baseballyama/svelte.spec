/-
  Annex D.6 (SvelteRender), components: a model of component instances on the client, their
  component contexts and context maps, the effect tree that their instantiation creates, the
  flushes that run their user effects (`onMount`, `onDestroy`, `$effect`), the block effects of
  branch slots (`{#if}` blocks and dynamic components) and the destruction of instances.

  The model follows the abstract operations step by step:
  * InstantiateComponent (sec-instantiatecomponent): a new component context whose parent is the
    current one; the instance script (`runScript`), then the template (`instL`), then the
    deferred user effects (step 4.c), which are appended after the effects of the template;
  * GetContextMap, setContext, getContext, hasContext, getAllContexts (sec-getcontextmap,
    sec-setcontext, sec-getcontext, sec-hascontext, sec-getallcontexts);
  * onMount and onDestroy (sec-onmount, sec-ondestroy) as user effects (sec-createusereffect),
    `$effect.pre` run at creation (sec-createpreeffect);
  * TraverseEffectTree and RunUserEffects (sec-traverseeffecttree, sec-runusereffects): the
    user effects that have not run yet run in tree order (`flushL`);
  * UpdateBranchSlot (sec-updatebranchslot) for the block effect of an `{#if}` block or of a
    dynamic component element (sec-instantiatecomponentelement): a branch whose key is selected
    again is kept, a new key creates the new branch (step 3) and then destroys the old one
    (step 4), comparing keys with SameValueZero;
  * DestroyEffect and DestroyEffectChildren (sec-destroyeffect, sec-destroyeffectchildren): the
    DOM nodes of the topmost destroyed branch are removed (step 1), then the teardowns run,
    children in order, each child's descendants before it;
  * mount and unmount (sec-mount, sec-unmount): the root context, with the `context` option.

  JavaScript is not modelled: a script is a list of the statements whose effects these clauses
  specify (`Stmt`), context keys are a type `K` whose equality is SameValueZero (keys are taken
  modulo SameValueZero, which is an equivalence relation, context.key), and values are a type `V`.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/

namespace SvelteRender.Comp

/-- The position of a node in the template tree: the index of each node on the way down, through
    component templates (the index of the child in the fragment) and branch slots (the key of the
    branch) (sec-annex-d-render-components). The root instance is at `[]`. -/
abbrev Path := List Nat

/-- A context map (sec-getcontextmap): a Map from keys to values, in insertion order. -/
abbrev CMap (K V : Type) := List (K × V)

section maps
variable {K V : Type} [DecidableEq K]

/-- `Map.prototype.set` (sec-setcontext step 3): a key that is present keeps its position and gets
    the new value; a new key is appended (context.all: entries in the order in which they were
    first set). -/
def cset (k : K) (v : V) : CMap K V → CMap K V
  | [] => [(k, v)]
  | (k', v') :: m => if k' = k then (k, v) :: m else (k', v') :: cset k v m

/-- `Map.prototype.get` (sec-getcontext step 2): the value of the key, or none (undefined). -/
def cget (k : K) : CMap K V → Option V
  | [] => none
  | (k', v') :: m => if k' = k then some v' else cget k m

/-- The keys of a context map in order (`getAllContexts().keys()`, context.all). -/
def ckeys (m : CMap K V) : List K := m.map Prod.fst

/-- A list of `setContext` calls applied in order to a map (sec-setcontext). -/
def applySets : List (K × V) → CMap K V → CMap K V
  | [], m => m
  | (k, v) :: xs, m => applySets xs (cset k v m)

end maps

/-- The statements of an instance script that the model interprets (sec-component-structure-runtime):
    * `set k v`: `setContext(k, v)` (sec-setcontext);
    * `get k`, `has k`, `all`: `console.log` of `getContext(k)`, `hasContext(k)` and of the keys of
      `getAllContexts()` (sec-getcontext, sec-hascontext, sec-getallcontexts);
    * `log`: a `console.log` call of the script; `pre`: a top-level `$effect.pre` whose callback
      logs, which runs when it is created (sec-createpreeffect, reactivity.effect.pre-during-init);
    * `onMount cleanup`: `onMount` with a callback that logs and returns a function that logs when
      `cleanup` (sec-onmount, lifecycle.onmount.cleanup);
    * `onDestroy`: `onDestroy` with a callback that logs (sec-ondestroy);
    * `effect teardown`: a top-level `$effect` whose callback logs, reads no state and returns a
      teardown that logs when `teardown` (sec-createusereffect). -/
inductive Stmt (K V : Type) where
  | set (k : K) (v : V)
  | get (k : K)
  | has (k : K)
  | all
  | log
  | pre
  | onMount (cleanup : Bool)
  | onDestroy
  | effect (teardown : Bool)
deriving Repr

/-- A template, as far as instances are concerned (sec-annex-d-render-components):
    * `comp script body`: a component element whose component has the instance script `script`
      and whose template contains the nodes `body` (component.instance.in-place); every other
      node of the template is irrelevant to these clauses and left out;
    * `slot s alts`: a branch slot (sec-createbranchslot) whose key is the value of the state `s`:
      an `{#if}` block (one alternative, the key `some 0` when the test is truthy and `none`
      otherwise) or a dynamic component element (component.dynamic.reactive) whose component is
      the alternative selected by the key (`none` for undefined or null, component.dynamic.nullish).
      The keys are compared with SameValueZero, which on `Option Nat` is equality. -/
inductive Tmpl (K V : Type) where
  | comp (script : List (Stmt K V)) (body : List (Tmpl K V))
  | slot (s : Nat) (alts : List (Tmpl K V))
deriving Repr

/-- The kind of a user effect created by a statement (sec-createusereffect): the callback of
    `onMount` (whose teardown is the function it returns, if any), of `onDestroy` (`onMount` of a
    function that returns the callback, sec-ondestroy), or of a top-level `$effect`. -/
inductive UKind where
  | onMount (cleanup : Bool)
  | onDestroy
  | effect (teardown : Bool)
deriving DecidableEq, Repr

/-- Whether running the effect calls user code that logs: the callbacks of `onMount` and `$effect`
    do, the effect of `onDestroy` only returns its teardown (sec-ondestroy step 3). -/
def UKind.logsRun : UKind → Bool
  | .onMount _ => true
  | .onDestroy => false
  | .effect _ => true

/-- Whether a run of the effect leaves a teardown (sec-runeffect step 8): the function returned by
    the `onMount` callback (lifecycle.onmount.cleanup), the `onDestroy` callback, the teardown of
    the `$effect`. -/
def UKind.teardown : UKind → Bool
  | .onMount c => c
  | .onDestroy => true
  | .effect t => t

/-- The effect tree (sec-reactivity-effect-lifecycle), as far as instances are concerned:
    * `user c r k ran`: the user effect of statement `r` of the instance at `c`, and whether it has
      run (it reads no signal, so it runs once, reactivity.effect.no-dependencies);
    * `slot s c chain alts key branch`: the block effect of the branch slot at `c`, with the
      component contexts of its enclosing instance (`chain`, the closure of the block), the
      alternatives, the key of its current branch and the effects of that branch, which are the
      children of the branch effect. The other block, render and `pre` effects have no teardown
      that the model observes and are left out. -/
inductive Eff (K V : Type) where
  | user (c : Path) (r : Nat) (k : UKind) (ran : Bool)
  | slot (s : Nat) (c : Path) (chain : List (Option (CMap K V))) (alts : List (Tmpl K V))
      (key : Option Nat) (branch : List (Eff K V))

/-- The observable events (`console.log` calls of the generated programs and DOM removals):
    * `init c r`: statement `r` of the instance at `c` logged while the script ran (`log`, `pre`);
    * `got c r v`, `had c r b`, `keys c r ks`: what `getContext`, `hasContext` and
      `getAllContexts` returned;
    * `run c r`: the callback of the user effect of statement `r` ran;
    * `teardown c r`: the teardown of that effect ran (an `onMount` cleanup, an `onDestroy`
      callback, an `$effect` teardown);
    * `removed c`: the DOM nodes of the branch whose content is at `c` were removed
      (sec-destroyeffect step 1). -/
inductive Ev (K V : Type) where
  | init (c : Path) (r : Nat)
  | got (c : Path) (r : Nat) (v : Option V)
  | had (c : Path) (r : Nat) (b : Bool)
  | keys (c : Path) (r : Nat) (ks : List K)
  | run (c : Path) (r : Nat)
  | teardown (c : Path) (r : Nat)
  | removed (c : Path)
deriving Repr

/-- The instance and the statement of an event (the removal of a branch has statement 0), by which
    PreOrd and PostOrd order events (component.instance.order, lifecycle.onmount.order). -/
def Ev.pos {K V : Type} : Ev K V → Path × Nat
  | .init c r | .got c r _ | .had c r _ | .keys c r _ | .run c r | .teardown c r => (c, r)
  | .removed c => (c, 0)

variable {K V : Type} [DecidableEq K]

/-! ## Component contexts -/

/-- The context map that GetContextMap (sec-getcontextmap step 3) copies for a component context
    whose map has not been created: that of the nearest ancestor whose map has been created, or a
    new empty map. `chain` lists the [[Contexts]] of the component contexts from the parent
    outwards; `none` is a map that has not been created. -/
def inherit : List (Option (CMap K V)) → CMap K V
  | [] => []
  | some m :: _ => m
  | none :: ch => inherit ch

/-- GetContextMap (sec-getcontextmap): the map of the context, created from `inh` on first use. -/
def ctxMap (inh : CMap K V) : Option (CMap K V) → CMap K V
  | some m => m
  | none => inh

/-- One statement of the instance script of the instance at `c` (sec-instantiatecomponent step
    4.a), number `r`, with the inherited map `inh` and the map `own` of the instance: the new map,
    the events and the deferred effects (sec-createusereffect step 3). -/
def stepStmt (c : Path) (inh : CMap K V) (r : Nat) (own : Option (CMap K V)) :
    Stmt K V → Option (CMap K V) × List (Ev K V) × List (Eff K V)
  | .set k v => (some (cset k v (ctxMap inh own)), [], [])
  | .get k => (some (ctxMap inh own), [.got c r (cget k (ctxMap inh own))], [])
  | .has k => (some (ctxMap inh own), [.had c r (cget k (ctxMap inh own)).isSome], [])
  | .all => (some (ctxMap inh own), [.keys c r (ckeys (ctxMap inh own))], [])
  | .log => (own, [.init c r], [])
  | .pre => (own, [.init c r], [])
  | .onMount cl => (own, [], [.user c r (.onMount cl) false])
  | .onDestroy => (own, [], [.user c r .onDestroy false])
  | .effect td => (own, [], [.user c r (.effect td) false])

/-- The instance script (sec-instantiatecomponent step 4.a): its statements in order, numbered
    from `r`. -/
def runScript (c : Path) (inh : CMap K V) : Nat → Option (CMap K V) → List (Stmt K V) →
    Option (CMap K V) × List (Ev K V) × List (Eff K V)
  | _, own, [] => (own, [], [])
  | r, own, s :: ss =>
    let x := stepStmt c inh r own s
    let y := runScript c inh (r + 1) x.1 ss
    (y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2)

/-! ## Instantiation -/

mutual
/-- InstantiateComponent and InstantiateFragment for a node at `p` (sec-instantiatecomponent,
    sec-instantiatecomponentelement), in the component contexts `chain` (the parent's outwards)
    and for the keys `σ` of the branch slots: the events and the effects appended to the children
    of the current effect. For a component: its script runs (step 4.a), then its template
    (step 4.b, in the contexts of the instance), then the deferred user effects are created after
    the effects of the template (step 4.c). For a branch slot: its block effect, with the branch
    of the current key (sec-createbranchslot, sec-updatebranchslot step 3). -/
def inst (σ : Nat → Option Nat) (chain : List (Option (CMap K V))) (p : Path) :
    Tmpl K V → List (Ev K V) × List (Eff K V)
  | .comp S b =>
    let x := runScript p (inherit chain) 0 none S
    let y := instL σ (x.1 :: chain) p 0 b
    (x.2.1 ++ y.1, y.2 ++ x.2.2)
  | .slot s alts =>
    let y := instSel σ chain p (σ s) 0 alts
    (y.1, [.slot s p chain alts (σ s) y.2])

/-- The nodes of a fragment at `p`, from position `i` (sec-instantiatefragment, in order). -/
def instL (σ : Nat → Option Nat) (chain : List (Option (CMap K V))) (p : Path) (i : Nat) :
    List (Tmpl K V) → List (Ev K V) × List (Eff K V)
  | [] => ([], [])
  | t :: ts =>
    let x := inst σ chain (p ++ [i]) t
    let y := instL σ chain p (i + 1) ts
    (x.1 ++ y.1, x.2 ++ y.2)

/-- The branch of key `key` of a slot at `p` (sec-createbranchslot, sec-updatebranchslot step 3):
    the alternative at that position, at `p ++ [key]`, or nothing (an undefined or null component,
    component.dynamic.nullish; a falsy `{#if}` test, if.update.switch). -/
def instSel (σ : Nat → Option Nat) (chain : List (Option (CMap K V))) (p : Path)
    (key : Option Nat) (i : Nat) : List (Tmpl K V) → List (Ev K V) × List (Eff K V)
  | [] => ([], [])
  | t :: ts => if key = some i then inst σ chain (p ++ [i]) t else instSel σ chain p key (i + 1) ts
end

/-! ## Flushes and destruction -/

mutual
/-- The user effects of an effect subtree in tree order (sec-traverseeffecttree step 2.d), with
    their instance, statement, kind and whether they have run. -/
def usersE : Eff K V → List (Path × Nat × UKind × Bool)
  | .user c r k ran => [(c, r, k, ran)]
  | .slot _ _ _ _ _ br => usersL br

/-- `usersE` of a list of effects, in tree order (sec-traverseeffecttree step 2.d). -/
def usersL : List (Eff K V) → List (Path × Nat × UKind × Bool)
  | [] => []
  | e :: es => usersE e ++ usersL es
end

mutual
/-- The user effects of a flush (sec-traverseeffecttree, sec-runusereffects): those that have not
    run yet run in tree order; the others are clean (they read no signal). -/
def flushE : Eff K V → List (Ev K V) × Eff K V
  | .user c r k ran =>
    if ran then ([], .user c r k true)
    else (if k.logsRun then [.run c r] else [], .user c r k true)
  | .slot s c ch alts key br =>
    let y := flushL br
    (y.1, .slot s c ch alts key y.2)

/-- `flushE` of a list of effects, in tree order (sec-traverseeffecttree, sec-runusereffects). -/
def flushL : List (Eff K V) → List (Ev K V) × List (Eff K V)
  | [] => ([], [])
  | e :: es =>
    let x := flushE e
    let y := flushL es
    (x.1 ++ y.1, x.2 :: y.2)
end

mutual
/-- The teardowns that DestroyEffect runs for a subtree (sec-destroyeffect step 2 and 5,
    sec-destroyeffectchildren): the children in order, each one's descendants before it. A user
    effect has a teardown when it has run and its run returned one. -/
def tdE : Eff K V → List (Ev K V)
  | .user c r k ran => if ran && k.teardown then [.teardown c r] else []
  | .slot _ _ _ _ _ br => tdL br

/-- `tdE` of a list of effects, children in order (sec-destroyeffectchildren). -/
def tdL : List (Eff K V) → List (Ev K V)
  | [] => []
  | e :: es => tdE e ++ tdL es
end

/-- Whether the slot has content for the key: an alternative at that position, so that the branch
    has DOM nodes to remove (sec-updatebranchslot step 4, sec-destroyeffect step 1). -/
def hasAlt (alts : List (Tmpl K V)) : Option Nat → Bool
  | none => false
  | some a => decide (a < alts.length)

/-- The destruction of the branch of key `key` of the slot at `c` (sec-updatebranchslot step 4,
    sec-destroyeffect): its DOM nodes are removed (step 1), then its teardowns run. -/
def destroyBranch (c : Path) (alts : List (Tmpl K V)) (key : Option Nat) (br : List (Eff K V)) :
    List (Ev K V) :=
  match key with
  | some a => if hasAlt alts key then .removed (c ++ [a]) :: tdL br else tdL br
  | none => tdL br

mutual
/-- The block and render effects of an update to the keys `σ'`, in tree order
    (sec-traverseeffecttree step 2.e): the block effect of a slot whose key is SameValueZero to the
    current one keeps its branch, whose effects are visited (sec-updatebranchslot step 1); for
    another key it creates the new branch (step 3) and then destroys the current one (step 4). -/
def updE (σ' : Nat → Option Nat) : Eff K V → List (Ev K V) × Eff K V
  | .user c r k ran => ([], .user c r k ran)
  | .slot s c ch alts key br =>
    if σ' s = key then
      let y := updL σ' br
      (y.1, .slot s c ch alts key y.2)
    else
      let y := instSel σ' ch c (σ' s) 0 alts
      (y.1 ++ destroyBranch c alts key br, .slot s c ch alts (σ' s) y.2)

/-- `updE` of a list of effects, in tree order (sec-traverseeffecttree step 2.e). -/
def updL (σ' : Nat → Option Nat) : List (Eff K V) → List (Ev K V) × List (Eff K V)
  | [] => ([], [])
  | e :: es =>
    let x := updE σ' e
    let y := updL σ' es
    (x.1 ++ y.1, x.2 :: y.2)
end

/-! ## mount, updates, unmount -/

/-- `mount` (sec-mount step 2): the root context, with [[Contexts]] the `context` option (`opt`),
    whose parent is the component context current when `mount` is called (`caller`, the contexts
    from that one outwards; `[]` outside any component), and the root instance at `[]`. The
    events are those of the synchronous instantiation; the effects are the children of the root
    effect. -/
def mount (σ : Nat → Option Nat) (caller : List (Option (CMap K V))) (opt : Option (CMap K V))
    (t : Tmpl K V) : List (Ev K V) × List (Eff K V) :=
  inst σ (opt :: caller) [] t

/-- A state change followed by `flushSync()` (sec-flush): the block effects of the update, then the
    user effects that have not run. -/
def step (σ' : Nat → Option Nat) (effs : List (Eff K V)) : List (Ev K V) × List (Eff K V) :=
  let x := updL σ' effs
  let y := flushL x.2
  (x.1 ++ y.1, y.2)

/-- `unmount` without `outro` (sec-unmount step 5): DestroyEffect of the root effect: the DOM nodes
    of the root instance are removed, then the teardowns run. -/
def unmount (effs : List (Eff K V)) : List (Ev K V) :=
  .removed [] :: tdL effs

/-! ## Erasing the run flags -/

mutual
/-- The effect tree without the run flags: its shape, the effects that exist with their kinds
    (sec-reactivity-effect-lifecycle), whether or not they have run. -/
def eraseE : Eff K V → Eff K V
  | .user c r k _ => .user c r k false
  | .slot s c ch alts key br => .slot s c ch alts key (eraseL br)

/-- `eraseE` of a list of effects (sec-reactivity-effect-lifecycle). -/
def eraseL : List (Eff K V) → List (Eff K V)
  | [] => []
  | e :: es => eraseE e :: eraseL es
end

/-! ## Run of the model -/

/-- The states that a run reaches (sec-annex-d-render-components): the effects after `mount` and
    the first flush, then after each `step`, with the keys of that step. -/
inductive Reach (caller : List (Option (CMap K V))) (opt : Option (CMap K V)) (t : Tmpl K V) :
    (Nat → Option Nat) → List (Eff K V) → Prop
  | mount (σ : Nat → Option Nat) :
      Reach caller opt t σ (flushL (mount σ caller opt t).2).2
  | step {σ : Nat → Option Nat} {effs : List (Eff K V)} (σ' : Nat → Option Nat) :
      Reach caller opt t σ effs → Reach caller opt t σ' (step σ' effs).2

/-! ## Relations on paths -/

/-- `p` is a prefix of `c`: the node at `c` is the node at `p` or inside it (the instance at `c`
    is `p` or a descendant, sec-component-context-record [[Parent]]). -/
def Pre (p c : Path) : Prop := ∃ s, c = p ++ s

/-- `p` is a proper prefix of `c`: the node at `c` is inside the node at `p` (a descendant
    instance, component.instance.order, lifecycle.ondestroy.order). -/
def SPre (p c : Path) : Prop := ∃ s, s ≠ [] ∧ c = p ++ s

/-- The node at `a` comes before the node at `b` in document order and neither contains the other
    (sec-instantiatefragment: the nodes of a fragment in order; component.instance.in-place). -/
def DocLT (a b : Path) : Prop :=
  ∃ q i j s t, i < j ∧ a = q ++ i :: s ∧ b = q ++ j :: t

/-- Pre-order on statements of instances: an instance before the instances inside it, earlier
    instances in document order first, statements of one instance in order
    (component.instance.order). -/
def PreOrd (a b : Path × Nat) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ SPre a.1 b.1 ∨ DocLT a.1 b.1

/-- Post-order on statements of instances: the instances inside an instance before it, earlier
    instances in document order first, statements of one instance in order
    (lifecycle.onmount.order, lifecycle.ondestroy.order). -/
def PostOrd (a b : Path × Nat) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ SPre b.1 a.1 ∨ DocLT a.1 b.1

/-! ## Where an instance is in a template -/

/-- `Loc σ p t c A S`: in the template `t` at `p`, with the keys `σ`, there is an instance at `c`
    whose instance script is `S` and the instance scripts of whose ancestors in `t`, from the
    outermost, are `A` (sec-component-context-record: the [[Parent]] of a component context is the
    context current when it is created). -/
inductive Loc (σ : Nat → Option Nat) : Path → Tmpl K V → Path → List (List (Stmt K V)) →
    List (Stmt K V) → Prop
  | here (p : Path) (S : List (Stmt K V)) (b : List (Tmpl K V)) : Loc σ p (.comp S b) p [] S
  | comp (p : Path) (S : List (Stmt K V)) (b : List (Tmpl K V)) (i : Nat) (t : Tmpl K V)
      (c : Path) (A : List (List (Stmt K V))) (S' : List (Stmt K V)) :
      b[i]? = some t → Loc σ (p ++ [i]) t c A S' → Loc σ p (.comp S b) c (S :: A) S'
  | slot (p : Path) (s : Nat) (alts : List (Tmpl K V)) (a : Nat) (t : Tmpl K V) (c : Path)
      (A : List (List (Stmt K V))) (S' : List (Stmt K V)) :
      σ s = some a → alts[a]? = some t → Loc σ (p ++ [a]) t c A S' → Loc σ p (.slot s alts) c A S'

/-- The `setContext` calls of a list of statements, in order (sec-setcontext). -/
def setsOf : List (Stmt K V) → List (K × V)
  | [] => []
  | .set k v :: ss => (k, v) :: setsOf ss
  | _ :: ss => setsOf ss

/-- The event that a context-reading statement logs with the map `m` (sec-getcontext,
    sec-hascontext, sec-getallcontexts), if it is one. -/
def readEv (c : Path) (r : Nat) (m : CMap K V) : Stmt K V → Option (Ev K V)
  | .get k => some (.got c r (cget k m))
  | .has k => some (.had c r (cget k m).isSome)
  | .all => some (.keys c r (ckeys m))
  | _ => none

/-- Whether an event is one of the context-reading events (sec-getcontext, sec-hascontext,
    sec-getallcontexts). -/
def Ev.isRead : Ev K V → Bool
  | .got .. | .had .. | .keys .. => true
  | _ => false

end SvelteRender.Comp
