/-
  Annex D.6 (SvelteRender), package 15-components-07: the current component context
  (sec-currentcomponentcontext) while components are initialized, while reactions run and run again,
  after an `await`, in event handlers, and through functions of other modules; the lifecycle functions
  (sec-lifecycle-functions) and `mount` (sec-component-mount) at each of these places.

  The machine executes programs (`Stmt`) in small steps with a control stack (`Instr`). An operation that
  changes the current component context saves the previous value in the instruction that restores it, as
  InstantiateComponent, `mount` and UpdateReaction do. A theorem about every state that can be reached
  (`Reach`) thus speaks about every point of the execution of every program, for any sequence of events.

  * Component contexts are the records `Ctx` of package 15-components-06, with GetContextMap, `getContext`,
    `hasContext`, `getAllContexts` and `setContext`; this module adds the mode, [[Initialized]], the active
    effect of each instance, and the check of `setContext` in async mode (context.set.after-init).
  * Reactions (`Reac`) are deriveds and effects of every kind that calls user code: `$effect`, `$effect.pre`,
    `onMount`, expressions of a template, `if` blocks, actions and attachments. Each has the component
    context that was current when it was created (context.in-reaction).
  * `step`: one step; `dispatch`: the start of an event; `play`: the execution of a list of events.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components06Laws

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap)
open SvelteRender.Pkg15Components06 (Val Lit Out Rec Ctx outside mapSets)

/-! ## Programs -/

/-- A call of a context function that reads (sec-getcontext, sec-hascontext, sec-getallcontexts). -/
inductive Query where
  | get (k : Lit)
  | has (k : Lit)
  | all

/-- A lifecycle function (sec-lifecycle-functions). -/
inductive Hook where
  | onMount
  | onDestroy
  | beforeUpdate
  | afterUpdate
deriving DecidableEq

/-- An effect that a component creates by its code: `$effect` (`user`), `$effect.pre` (`pre`), the update
    of an expression of the template (`text`), an `if` block (`block`), an action (`action`) and an
    attachment (`attach`). -/
inductive EKind where
  | user
  | pre
  | text
  | block
  | action
  | attach
deriving DecidableEq

/-- Code. The number `l` labels the result in the log.
    * `read`, `set`: a call of a context function;
    * `hook l h fn`: `h(() => { fn })`;
    * `say`: `console.log(l)`;
    * `state i`, `inc i`: a read of the state `i`, and `i += 1`;
    * `derived d fn`: the variable `d` becomes a new `$derived.by(() => { fn })`; `use d` reads it;
    * `effect k fn`: an effect of kind `k` with the callback `fn`;
    * `guard i odd body`: only in the function of a block, `{#if i is odd}body{/if}` (or even);
    * `teardown fn`: the callback of an effect returns `() => { fn }`;
    * `call fn`: a call of a function of another module with the body `fn`;
    * `handler fn`: `fn` becomes an event handler (or a timer callback);
    * `await`: a top-level `await` of an instance script (async mode);
    * `comp runes script template children`: a component element; `children` is its content, that is the
      `children` snippet; `render` is `{@render children()}`;
    * `mount opt runes script template`: `mount(Component, { context })`. -/
inductive Stmt where
  | read (l : Nat) (q : Query)
  | set (l : Nat) (k v : Lit)
  | hook (l : Nat) (h : Hook) (fn : List Stmt)
  | say (l : Nat)
  | state (i : Nat)
  | inc (i : Nat)
  | derived (d : Nat) (fn : List Stmt)
  | use (d : Nat)
  | effect (k : EKind) (fn : List Stmt)
  | guard (i : Nat) (odd : Bool) (body : List Stmt)
  | teardown (fn : List Stmt)
  | call (fn : List Stmt)
  | handler (fn : List Stmt)
  | await
  | comp (runes : Bool) (script template children : List Stmt)
  | render
  | mount (opt : Option (List (Lit × Lit))) (runes : Bool) (script template : List Stmt)

/-- The environment of code: `kids` is the `children` snippet of the component whose template or script
    the code is part of, with its own environment; `host` is, in the content of a snippet, the component
    context that was current when `{@render}` rendered it (context.snippet-content). -/
inductive Env where
  | mk (host : Option Nat) (kids : Option (List Stmt × Env))

/-- The context of the component that renders the snippet that the code is part of. -/
def Env.host : Env → Option Nat
  | .mk b _ => b

/-- The `children` snippet that the code can render. -/
def Env.kids : Env → Option (List Stmt × Env)
  | .mk _ k => k

/-- The environment of code that is called later without a component: a handler or a teardown. -/
def Env.free (e : Env) : Env := .mk none e.kids

/-- The environment of the content of a snippet that is rendered while the context `c` is current. -/
def Env.at (e : Env) (c : Option Nat) : Env := .mk c e.kids

/-- The environment of code outside of a component. -/
def Env.top : Env := .mk none none

/-- A function: its code and its environment. -/
structure Clo where
  body : List Stmt
  env : Env

/-! ## The state -/

/-- What a node of the effect tree, or a derived, is: an effect of the code of a component, the effect of
    `onMount` and `onDestroy` (sec-onmount step 4), the branch of a block, the root of a mounted tree, or a
    derived. -/
inductive Kind where
  | eff (k : EKind)
  | hook
  | branch
  | root
  | derived
deriving DecidableEq

/-- A dependency with the version that was read: a state or a derived (sec-updatereaction). -/
inductive Dep where
  | state (i v : Nat)
  | der (d v : Nat)
deriving DecidableEq

/-- A derived or an effect. `ctx` is its [[Context]], the component context that was current when it was
    created (sec-createeffect, sec-updatereaction step 4); `fn` its function, a list for the legacy
    callbacks that run one after the other (sec-legacy-lifecycle-client); `parent` the effect that was
    active; `track` is false when the function is called by Untrack (sec-onmount step 4.a); `detached` is true
    for the root of a mounted tree whose parent has been destroyed or has run again: the tree stays. -/
structure Reac where
  kind : Kind
  ctx : Option Nat
  fn : List Clo
  parent : Option Nat
  track : Bool
  deps : List Dep := []
  ran : Bool := false
  alive : Bool := true
  teardowns : List Clo := []
  detached : Bool := false
  ver : Nat := 0

/-- An element of [[DeferredEffects]] of the component context `ctx` (sec-createusereffect step 3). -/
structure Deferred where
  ctx : Nat
  kind : Kind
  fn : List Clo
  track : Bool

/-- The lists of callbacks of a legacy component context: [[BeforeUpdate]], [[AfterUpdate]] and those of
    `onMount` (sec-legacy-lifecycle-registration). -/
inductive LKind where
  | before
  | mount
  | after
deriving DecidableEq

/-- One element of the control stack.
    * `stmt`: a statement; `script as e c`: the rest of the instance script of the instance `c`;
    * `legacyInit c`: the end of the script of a legacy component (sec-legacy-lifecycle-client);
    * `endInit c p q`: InstantiateComponent steps 4.c, 5 and 6; `p` and `q` are the component context and the
      running reaction to restore;
    * `endMount`: `mount` step 2.e; `endRun`: UpdateReaction step 9; `endBranch`: the end of the creation of
      a branch; `endTears`: the end of teardown functions;
    * `resume c as e`: the script of `c` continues after an `await`; `endResume`: it stops;
    * `refresh r`: a derived is read or an effect is scheduled: it runs if it is dirty; `scan` and `cmp`
      compare the versions of its deriveds; `dep r`: the running reaction has read the derived `r`; `tears r`, `start r`: its teardowns, then UpdateReaction;
    * `kill r`: DestroyEffect; `passR`, `passU`, `flush`: Flush. -/
inductive Instr where
  | stmt (a : Stmt) (e : Env)
  | script (as : List Stmt) (e : Env) (c : Nat)
  | legacyInit (c : Nat)
  | endInit (c : Nat) (p q : Option Nat)
  | endMount (c : Nat) (p q f : Option Nat)
  | endRun (r : Nat) (p q f : Option Nat)
  | endBranch (b : Nat) (q f : Option Nat)
  | endTears (q : Option Nat)
  | resume (c : Nat) (as : List Stmt) (e : Env)
  | endResume (c : Nat)
  | refresh (r : Nat)
  | scan (r : Nat) (ds : List (Nat × Nat))
  | dep (r : Nat)
  | cmp (r d v : Nat) (ds : List (Nat × Nat))
  | tears (r : Nat)
  | start (r : Nat)
  | kill (r : Nat)
  | passR
  | passU
  | flush

/-- The client or the server, and whether async mode is enabled (sec-setcontext step 2). -/
structure Cfg where
  server : Bool := false
  async : Bool := false

/-- The state. `x` has the component context records and CurrentComponentContext (`x.cur`); `runes`,
    `inited`, `home` and `born` have, for each record, the mode of the component, [[Initialized]], the
    effect that was active when the instance was created, and the number of entries that had been set when
    the context first called a context function, or, before that, when it was created (`born` is read by
    theorems only; see `touch`). `rs` are the reactions by number, `run` is ActiveReaction and
    `eff` the active effect. `states` are the values of the states, `vars` the deriveds of the program. -/
structure St where
  x : Ctx := ⟨[], none, [], []⟩
  runes : List Bool := []
  inited : List Bool := []
  home : List (Option Nat) := []
  born : List Nat := []
  rs : List Reac := []
  run : Option Nat := none
  eff : Option Nat := none
  deferred : List Deferred := []
  legacy : List (Nat × LKind × Clo) := []
  states : List Nat := List.replicate 8 0
  vars : List (Nat × Nat) := []
  handlers : List Clo := []
  waiting : List (Nat × List Stmt × Env) := []
  dirty : Bool := false
  code : List Instr := []
  log : List (Nat × Out) := []

/-! ## The operations -/

/-- The statements of a function body, to be executed one after the other. -/
def stmts (as : List Stmt) (e : Env) : List Instr := as.map (.stmt · e)

/-- The statements of functions that are called one after the other. -/
def bodies (cs : List Clo) : List Instr := cs.flatMap fun c => stmts c.body c.env

/-- A new component context whose [[Parent]] is the current one becomes current (sec-instantiatecomponent
    steps 1-3, sec-mount step 2.b); `g` is the `context` option. -/
def enter (s : St) (g : Option (List (Val × Val))) (runes : Bool) : St :=
  { s with
    x := { s.x with recs := s.x.recs ++ [⟨g, s.x.cur, g.map fun es => mapSets es []⟩],
                    cur := some s.x.recs.length }
    runes := s.runes ++ [runes]
    inited := s.inited ++ [false]
    home := s.home ++ [s.eff]
    born := s.born ++ [s.x.sets.length] }

/-- A new reaction: its [[Context]] is the current component context, its parent the active effect
    (sec-createeffect). -/
def create (s : St) (k : Kind) (fn : List Clo) (track : Bool) : St :=
  { s with rs := s.rs ++ [{ kind := k, ctx := s.x.cur, fn := fn, parent := s.eff, track := track }] }

/-- [[Initialized]] of the current component context. -/
def St.isInit (s : St) (c : Nat) : Bool := s.inited.getD c true

/-- CreateUserEffect (sec-createusereffect): during the initialization of an instance the effect is
    deferred to its end; otherwise it is created at once and runs in the next flush. Outside of a
    component and of a reaction nothing is created (the error `effect_orphan`). -/
def userEffect (s : St) (k : Kind) (fn : List Clo) (track : Bool) : St :=
  match s.run, s.x.cur with
  | none, none => s
  | none, some c =>
    if s.isInit c then { create s k fn track with dirty := true }
    else { s with deferred := s.deferred ++ [⟨c, k, fn, track⟩] }
  | some _, _ => { create s k fn track with dirty := true }

/-- `born` after a call of a context function: the first call of the current component context, which
    creates its map (sec-getcontextmap step 3), is noted. -/
def touch (x : Ctx) (born : List Nat) : List Nat :=
  match x.cur with
  | none => born
  | some c => if (x.recs[c]?).any (·.map.isNone) then born.set c x.sets.length else born

/-- The result of a context function that reads, and the records after it. -/
def query (x : Ctx) : Query → Ctx × Out
  | .get k => x.get k.val
  | .has k => x.has k.val
  | .all => x.all

/-- `setContext(k, v)` (sec-setcontext): GetContextMap, then in async mode the check of step 2, and then
    steps 3 and 4 (`Ctx.set`). -/
def setContext (cfg : Cfg) (s : St) (k v : Val) : Ctx × Out :=
  match s.x.getMap with
  | none => (s.x, outside)
  | some (c, _, y) =>
    if cfg.async && (s.isInit c || s.run.isSome) then (y, .err "set_context_after_init") else s.x.set k v

/-- The list of a lifecycle function in a legacy component (sec-legacy-lifecycle-registration). -/
def Hook.list : Hook → LKind
  | .beforeUpdate => .before
  | .afterUpdate => .after
  | _ => .mount

/-- The function that a lifecycle function registers: `onDestroy(fn)` is `onMount(() => fn)`
    (sec-ondestroy step 3). -/
def Hook.fn : Hook → List Stmt → List Stmt
  | .onDestroy, fn => [.teardown fn]
  | _, fn => fn

/-- Whether a lifecycle function is `beforeUpdate` or `afterUpdate`. -/
def Hook.update : Hook → Bool
  | .beforeUpdate | .afterUpdate => true
  | _ => false

/-- A call of a lifecycle function (sec-onmount, sec-ondestroy, sec-legacy-lifecycle-registration) with the
    callback `fn`: the state and the result. On the server, `onMount`, `beforeUpdate` and `afterUpdate` do
    nothing; `onDestroy` is not modelled further there (its callbacks do not run in the model). -/
def lifecycle (cfg : Cfg) (s : St) (h : Hook) (fn : Clo) : St × Out :=
  if cfg.server then (s, .val .undef)
  else match s.x.cur with
    | none => (s, outside)
    | some c =>
      if s.runes.getD c true then
        if h.update then (s, .err "lifecycle_legacy_only")
        else (userEffect s .hook [⟨h.fn fn.body, fn.env⟩] false, .val .undef)
      else ({ s with legacy := s.legacy ++ [(c, h.list, ⟨h.fn fn.body, fn.env⟩)] }, .val .undef)

/-- A reaction that has read a signal has it as a dependency (sec-get), once, unless it runs its function
    by Untrack. -/
def addDep (s : St) (d : Dep) : St :=
  match s.run with
  | none => s
  | some r => { s with rs := s.rs.modify r fun R =>
      if R.track && !R.deps.contains d then { R with deps := R.deps ++ [d] } else R }

/-- The version of the derived `d`. -/
def St.verOf (s : St) (d : Nat) : Nat := match s.rs[d]? with | some R => R.ver | none => 0

/-- The live children of the effect `r` in the order of their creation. -/
def children (s : St) (r : Nat) : List Nat :=
  (List.range s.rs.length).filter fun i => match s.rs[i]? with
    | some R => R.alive && R.parent == some r && !R.detached && R.kind != .derived
    | none => false

/-- Whether the kind of the reaction `i` satisfies `p`. -/
def St.kindIs (s : St) (i : Nat) (p : Kind → Bool) : Bool :=
  match s.rs[i]? with | some R => p R.kind | none => false

/-- The live effect `r` and its live descendants, each before its children (sec-flush: a flush visits the
    effect tree in this order). The first argument bounds the depth. -/
def tree (s : St) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, r => r :: (children s r).flatMap (tree s n)

/-- The live effects whose kind satisfies `p`, in the order of the effect tree. -/
def effects (s : St) (p : Kind → Bool) : List Nat :=
  let roots := (List.range s.rs.length).filter fun i => match s.rs[i]? with
    | some R => R.alive && (R.parent.isNone || R.detached) && R.kind != .derived
    | none => false
  (roots.flatMap (tree s s.rs.length)).filter (s.kindIs · p)

/-- The kinds that a flush runs before the user effects (sec-flush). -/
def Kind.isRender : Kind → Bool
  | .eff .pre | .eff .text | .eff .block => true
  | _ => false

/-- The kinds that a flush runs after the DOM has been updated (sec-flush): `$effect`, `onMount`, actions
    and attachments. -/
def Kind.isUser : Kind → Bool
  | .eff .user | .eff .action | .eff .attach | .hook => true
  | _ => false

/-- The live children of `r` that are destroyed with it: all but the trees that it has mounted
    (sec-destroyeffect). -/
def victims (s : St) (r : Nat) : List Nat := (children s r).filter fun i => s.kindIs i (· != .root)

/-- What a run of the reaction `r` does: its child effects are destroyed (the branch of a block stays), its
    teardowns run, and then its function (sec-updatereaction). -/
def begin (s : St) (r : Nat) : List Instr :=
  ((victims s r).filter fun i => s.kindIs i (· != .branch)).map .kill ++ [.tears r, .start r]

/-- The trees that the effect `r` has mounted no longer belong to it (sec-destroyeffect). -/
def detach (r : Nat) (R : Reac) : Reac :=
  if R.kind = .root ∧ R.parent = some r then { R with detached := true } else R

/-- The states whose version a reaction has read are not the current ones: it is dirty. -/
def stale (s : St) (R : Reac) : Bool :=
  R.deps.any fun | .state i v => s.states.getD i 0 != v | .der _ _ => false

/-- The deriveds among the dependencies. -/
def ders (R : Reac) : List (Nat × Nat) :=
  R.deps.filterMap fun | .der d v => some (d, v) | .state _ _ => none

/-- The callbacks of one list of the legacy context `c`. -/
def callbacks (s : St) (c : Nat) (k : LKind) : List Clo :=
  s.legacy.filterMap fun e => if e.1 = c ∧ e.2.1 = k then some e.2.2 else none

/-- The deferred effects of the instance `c` at the end of its initialization. An `onMount` callback that a
    legacy component registers after its script is among them. -/
def due (s : St) (c : Nat) : List Deferred :=
  s.deferred.filter (·.ctx = c) ++ (callbacks s c .mount).map fun f => ⟨c, .hook, [f], false⟩

/-- One statement (sec-context-functions, sec-lifecycle-functions, sec-createeffect,
    sec-instantiatecomponent, sec-mount). `t` is the rest of the control stack. -/
def exec (cfg : Cfg) (s : St) (e : Env) (t : List Instr) : Stmt → St
  | .read l q => let r := query s.x q; { s with x := r.1, born := touch s.x s.born, code := t, log := s.log ++ [(l, r.2)] }
  | .set l k v => let r := setContext cfg s k.val v.val
    { s with x := r.1, born := touch s.x s.born, code := t, log := s.log ++ [(l, r.2)] }
  | .hook l h fn => let r := lifecycle cfg s h ⟨fn, e⟩; { r.1 with code := t, log := s.log ++ [(l, r.2)] }
  | .say l => { s with code := t, log := s.log ++ [(l, .val .undef)] }
  | .state i => { addDep s (.state i (s.states.getD i 0)) with code := t }
  | .inc i => { s with states := s.states.modify i (· + 1), dirty := true, code := t }
  | .derived d fn => { create s .derived [⟨fn, e⟩] true with vars := (d, s.rs.length) :: s.vars, code := t }
  | .use d => match s.vars.lookup d with
    | none => { s with code := t }
    | some r => { s with code := .refresh r :: .dep r :: t }
  | .effect k fn =>
    if cfg.server then
      { s with code := if k = .text ∨ k = .block then stmts fn e ++ t else t }
    else if k = .user then { userEffect s (.eff k) [⟨fn, e⟩] true with code := t }
    else if k = .action ∨ k = .attach then
      { create s (.eff k) [⟨fn, e⟩] (k = .attach) with dirty := true, code := t }
    else { create s (.eff k) [⟨fn, e⟩] true with code := .refresh s.rs.length :: t }
  | .guard i odd body =>
    let on := (s.states.getD i 0 % 2 == 1) == odd
    if cfg.server then { s with code := if on then stmts body e ++ t else t }
    else match s.run with
      | none => { s with code := t }
      | some r =>
        let s' := addDep s (.state i (s.states.getD i 0))
        match on, (children s r).find? (s.kindIs · (· == .branch)) with
        | true, none => { create s' .branch [] true with
            run := none, eff := some s.rs.length, code := stmts body e ++ .endBranch s.rs.length s.run s.eff :: t }
        | false, some b => { s' with code := .kill b :: t }
        | _, _ => { s' with code := t }
  | .teardown fn => match s.run with
    | none => { s with code := t }
    | some r => { s with
        rs := s.rs.modify r fun R => { R with teardowns := R.teardowns ++ [⟨fn, e.free⟩] }, code := t }
  | .call fn => { s with code := stmts fn e ++ t }
  | .handler fn => { s with handlers := s.handlers ++ [⟨fn, e.free⟩], code := t }
  | .await => { s with code := t }
  | .comp runes script template children =>
    let c := s.x.recs.length
    let env := Env.mk none (some (children, e))
    { enter s none runes with
      run := none
      code := .script script env c :: .legacyInit c :: (stmts template env ++ .endInit c s.x.cur s.run :: t) }
  | .render => match e.kids with
    | none => { s with code := t }
    | some (body, e') => { s with code := stmts body (e'.at s.x.cur) ++ t }
  | .mount opt runes script template =>
    if cfg.server then { s with code := t }
    else
      { enter { create s .root [] true with eff := some s.rs.length }
          (opt.map (·.map fun kv => (kv.1.val, kv.2.val))) false with
        run := none
        dirty := true
        code := .stmt (.comp runes script template []) .top ::
          .endMount s.x.recs.length s.x.cur s.run s.eff :: t }

/-- The effects of a legacy component at the end of its script (sec-legacy-lifecycle-client): the `pre`
    effect of `beforeUpdate`, which runs at once, and the deferred effects of `onMount` and `afterUpdate`. -/
def legacyInit (s : St) (c : Nat) (t : List Instr) : St :=
  let b := callbacks s c .before
  let m := callbacks s c .mount
  let a := callbacks s c .after
  let s' := if b.isEmpty then s else create s (.eff .pre) b true
  { s' with
    legacy := s.legacy.filter (·.1 ≠ c)
    deferred := s.deferred ++ (if m.isEmpty then [] else [⟨c, .hook, m, false⟩]) ++
      (if a.isEmpty then [] else [⟨c, .eff .user, a, true⟩])
    code := if b.isEmpty then t else .refresh s.rs.length :: t }

/-- One step of the machine: the first element of the control stack is executed. -/
def step (cfg : Cfg) (s : St) : St :=
  match s.code with
  | [] => s
  | i :: t => match i with
    | .stmt a e => exec cfg s e t a
    | .script as e c => match as with
      | [] => { s with code := t }
      | .await :: as => { s with waiting := s.waiting ++ [(c, as, e)], code := t }
      | a :: as => { s with code := .stmt a e :: .script as e c :: t }
    | .legacyInit c => legacyInit s c t
    | .endInit c p q => { s with
        rs := s.rs ++ (due s c).map fun d =>
          { kind := d.kind, ctx := s.x.cur, fn := d.fn, parent := s.eff, track := d.track }
        deferred := s.deferred.filter (·.ctx ≠ c)
        legacy := s.legacy.filter (·.1 ≠ c)
        inited := s.inited.set c true
        x := { s.x with cur := p }, run := q, dirty := true, code := t }
    | .endMount c p q f => { s with
        inited := s.inited.set c true, x := { s.x with cur := p }, run := q, eff := f, code := t }
    | .endRun r p q f => { s with
        rs := s.rs.modify r fun R => { R with ver := R.ver + 1 }
        x := { s.x with cur := p }, run := q, eff := f, code := t }
    | .endBranch _ q f => { s with run := q, eff := f, code := t }
    | .endTears q => { s with run := q, code := t }
    | .resume c as e => { s with
        x := { s.x with cur := some c }, run := none, eff := s.home.getD c none
        code := .script as e c :: .endResume c :: t }
    | .endResume _ => { s with x := { s.x with cur := none }, run := none, eff := none, code := t }
    | .refresh r => match s.rs[r]? with
      | none => { s with code := t }
      | some R =>
        if !R.alive then { s with code := t }
        else if !R.ran || stale s R then { s with code := begin s r ++ t }
        else { s with code := .scan r (ders R) :: t }
    | .scan r ds => match ds with
      | [] => { s with code := t }
      | (d, v) :: ds => { s with code := .refresh d :: .cmp r d v ds :: t }
    | .dep r => { addDep s (.der r (s.verOf r)) with code := t }
    | .cmp r d v ds =>
      if s.verOf d = v then { s with code := .scan r ds :: t }
      else { s with code := begin s r ++ t }
    | .tears r => match s.rs[r]? with
      | none => { s with code := t }
      | some R => { s with
          rs := (s.rs.modify r fun R => { R with teardowns := [] }).map (detach r)
          run := none, code := bodies R.teardowns ++ .endTears s.run :: t }
    | .start r => match s.rs[r]? with
      | none => { s with code := t }
      | some R => { s with
          rs := s.rs.modify r fun R => { R with deps := [], ran := true }
          x := { s.x with cur := R.ctx }, run := some r
          eff := if R.kind = .derived then R.parent else some r
          code := bodies R.fn ++ .endRun r s.x.cur s.run s.eff :: t }
    | .kill r =>
      if s.kindIs r (fun _ => true) && (s.rs[r]?.any (·.alive)) then
        { s with
          rs := s.rs.modify r fun R => { R with alive := false }
          code := (victims s r).map .kill ++ .tears r :: t }
      else { s with code := t }
    | .passR => { s with code := (effects s Kind.isRender).map .refresh ++ t }
    | .passU => { s with code := (effects s Kind.isUser).map .refresh ++ t }
    | .flush =>
      if s.dirty then { s with dirty := false, code := .passR :: .passU :: .flush :: t }
      else { s with code := t }

/-! ## Events -/

/-- What starts when no code runs: code of the page outside of any component, for example a `mount` call or
    a timer callback (`run`); an event handler that a component has registered (`click`); and the
    continuation of the instance scripts whose awaited promises are settled (`resume`). Each is followed by
    a flush. -/
inductive Event where
  | run (fn : List Stmt)
  | click (h : Nat)
  | resume

/-- The control stack of an event. -/
def dispatch (s : St) : Event → St
  | .run fn => { s with code := stmts fn .top ++ [.flush] }
  | .click h => { s with code := (match s.handlers[h]? with | some f => stmts f.body f.env | none => []) ++ [.flush] }
  | .resume => { s with waiting := [], code := (s.waiting.map fun w => .resume w.1 w.2.1 w.2.2) ++ [.flush] }

/-- The states that a program can reach: by steps, and by events when no code runs. -/
inductive Reach (cfg : Cfg) : St → Prop where
  | init : Reach cfg {}
  | step {s : St} : Reach cfg s → Reach cfg (step cfg s)
  | event {s : St} (ev : Event) : Reach cfg s → s.code = [] → Reach cfg (dispatch s ev)

/-- `t` is a state that the execution reaches from `s`. -/
inductive Later (cfg : Cfg) (s : St) : St → Prop where
  | refl : Later cfg s s
  | step {t : St} : Later cfg s t → Later cfg s (step cfg t)
  | event {t : St} (ev : Event) : Later cfg s t → t.code = [] → Later cfg s (dispatch t ev)

/-- At most `n` steps, until no code is left. -/
def settle (cfg : Cfg) : Nat → St → St
  | 0, s => s
  | n + 1, s => if s.code.isEmpty then s else settle cfg n (step cfg s)

/-- The execution of events one after the other, each with at most `n` steps. An event is skipped when the
    code of the previous one has not ended. -/
def play (cfg : Cfg) (n : Nat) (evs : List Event) : St :=
  evs.foldl (fun s ev => if s.code.isEmpty then settle cfg n (dispatch s ev) else s) {}

/-! ## What the theorems speak about -/

/-- What the code that runs is part of: the initialization of the instance `c` (`init`), a run of the
    reaction `r`, the root context of a `mount` call, or the rest of an instance script after an `await`. -/
inductive Act where
  | init (c : Nat)
  | react (r : Nat)
  | root (c : Nat)
  | resumed (c : Nat)
deriving DecidableEq

/-- The innermost of these on the control stack, and `none` when the code is part of no component: it is
    called by the page, an event or a timer. It does not look at the current component context. The content
    of a branch is part of the run of its block; a teardown function is called by what surrounds it. -/
def act : List Instr → Option Act
  | [] => none
  | .endInit c _ _ :: _ => some (.init c)
  | .endMount c _ _ _ :: _ => some (.root c)
  | .endRun r _ _ _ :: _ => some (.react r)
  | .endResume c :: _ => some (.resumed c)
  | _ :: t => act t

/-- Whether the innermost activity itself calls the code: the code is not the content of a branch that a
    block creates, nor a teardown function. -/
def plain : List Instr → Bool
  | [] => true
  | .endInit _ _ _ :: _ | .endMount _ _ _ _ :: _ | .endRun _ _ _ _ :: _ | .endResume _ :: _ => true
  | .endBranch _ _ _ :: _ | .endTears _ :: _ => false
  | _ :: t => plain t

end SvelteRender.Pkg15Components07
