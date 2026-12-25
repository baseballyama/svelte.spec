/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: failed mounts, failed hydration and the
  recovery from it, as programs on a node store with effects (sec-mount, sec-hydrate,
  sec-hydrateroot, sec-hydration-mismatch).

  `SvelteSSR.hydrate` and `Api.hydrateApi` say what a failure leaves by definition. Here a mount or
  a hydration is a sequence of steps on a state:

  * the nodes of the document (`kind`, `kids`), in which a mount inserts nodes directly into the
    target, one by one, so that a failure at any step leaves a part of the content in it;
  * the effects: containers (the root of an instance, the branch of a block) in a tree, and what
    was made in each of them: nodes, text effects, listeners of `svelte:window`, `svelte:document`
    and `svelte:body`, `$effect` callbacks and intros that wait for the next flush, content that
    waits for async work;
  * the warnings, and what the user code logged.

  Nothing restores an earlier state: when an instantiation fails, `destroy` walks the tree of the
  containers under the failed root and undoes what was made in them, as DestroyEffect does. What
  was made without a container under that root would stay. That nothing stays is what the theorems
  of `Pkg18SsrHydration04Mount.lean` and `Pkg18SsrHydration04Hydrate.lean` state.

  One function, `inst`, instantiates a template, for `mount` (it creates nodes) and for `hydrate`
  (it claims the nodes at a cursor). A template (`Tm`) is a component tree for given values of its
  expressions, and says at which step an exception is thrown; the template that `hydrate`
  instantiates first and the one that it mounts after a failure are two arguments, because the
  values and the exceptions may differ.
-/
import SvelteSSR.Theorems
import SvelteRender.MotionMachine

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-! ## Templates -/

/-- An exception: a value thrown by user code, or a Svelte runtime error with its code
    (api.hydrate.user-exception, api.hydrate.svelte-error). -/
inductive Exc where
  | user (v : String)
  | svelte (code : String)
deriving Repr, DecidableEq, Inhabited

/-- The global targets of listeners (sec-svelte-window, sec-svelte-document, sec-svelte-body). -/
inductive Glob where
  | window | document | body
deriving Repr, DecidableEq, Inhabited

/-- The expression of a text: a value, or a reactive state variable `c` that is declared outside
    the component, so that all instances read the same one. -/
inductive Ex where
  | lit (s : String)
  | cell (c : String)
deriving Repr, DecidableEq, Inhabited

/-- A template, in the order in which its parts are evaluated: a text run; an `{@html}` tag whose
    value has no markup; an element, with an `in:` directive (`some true`: global); a listener of
    `svelte:window`, `svelte:document` or `svelte:body`; `$effect`; a call of `console.log`; an
    exception thrown at this step (by a script or by an expression); the check of the keys of an
    each block, after its items (sec-each-block); a block that shows its branch `b`; a component
    instance; an error boundary with a `failed` snippet that shows a text; content that waits for
    async work, with what it is when it is instantiated for the first time and what it is when it
    has to be rendered again. -/
inductive Tm where
  | text (e : Ex)
  | html (s : String)
  | el (tag : String) (tr : Option Bool) (kids : List Tm)
  | on (g : Glob) (type handler : String)
  | eff (h : String)
  | say (s : String)
  | throws (e : Exc)
  | keys (ks : List String)
  | block (b : Nat) (kids : List Tm)
  | comp (kids : List Tm)
  | bound (kids : List Tm) (failed : String)
  | wait (first again : List Tm)

/-! ## The state -/

/-- What a node of the document is: a text, an element, the opening marker of a block with its
    branch (0 also for the root, boundaries, `{@html}` and waiting content), a closing marker,
    another node (sec-hydration-markers). -/
inductive NK where
  | text (s : String)
  | el (tag : String)
  | start (b : Nat)
  | stop
  | other
deriving Repr, DecidableEq, Inhabited

/-- A tree of nodes of the document with their handles, as the hydration reads it from the cursor
    on. -/
inductive DT where
  | text (i : Nat) (s : String)
  | el (i : Nat) (tag : String) (kids : List DT)
  | start (i : Nat) (b : Nat)
  | stop (i : Nat)
  | other (i : Nat)
deriving Repr, Inhabited

/-- The node of a tree. -/
def DT.id : DT → Nat
  | .text i _ | .el i _ _ | .start i _ | .stop i | .other i => i

/-- The cursor: `none` when nodes are created, otherwise the nodes not yet claimed among the
    siblings (sec-hydrateroot). -/
abbrev Cur := Option (List DT)

/-- What runs at the next flush: the callback of an `$effect`, the intro of an element
    (sec-maybescheduleintro). -/
inductive Q where
  | user (h : String)
  | intro (tag : String)
deriving Repr, DecidableEq, Inhabited

/-- What an instantiation depends on: the parent node `p`, the container `e` of the effects made
    now, the node before which nodes are inserted (none: at the end), IntrosEnabled, development
    mode, and the innermost scoping block (sec-transition-scopes): none, or whether it has run. -/
structure Env where
  p : Nat
  e : Nat
  before : Option Nat := none
  intro : Bool := true
  dev : Bool := false
  inner : Option Bool := none

/-- Content that waits for async work: where it is, the nodes of the server output that it will
    claim (none: it creates its nodes), and its template. -/
structure Task where
  env : Env
  cur : Cur
  first : List Tm
  again : List Tm

/-- The state of the page and of the runtime. Handles from `len` on are not in use; containers from
    `nextE` on do not exist. The first component of the entries of `own`, `binds`, `lis`, `queue`
    and `tasks` is the container in which they were made. -/
structure St where
  len : Nat := 0
  kind : Nat → NK := fun _ => .other
  kids : Nat → List Nat := fun _ => []
  nextE : Nat := 0
  conts : List (Nat × Nat) := []
  own : List (Nat × Nat) := []
  binds : List (Nat × Nat × String) := []
  lis : List (Nat × Glob × String × String) := []
  queue : List (Nat × Q) := []
  tasks : List (Nat × Task) := []
  cells : String → String := fun _ => ""
  warns : List String := []
  log : List String := []

/-- The value of an expression. -/
def Ex.val (e : Ex) (cells : String → String) : String :=
  match e with
  | .lit s => s
  | .cell c => cells c

/-! ## Steps -/

/-- Insert `n` before the child `a`, or at the end. -/
def insB (a : Option Nat) (n : Nat) (l : List Nat) : List Nat :=
  match a with
  | none => l ++ [n]
  | some j => l.takeWhile (· != j) ++ n :: l.dropWhile (· != j)

/-- Change one value of a function. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

/-- Create a node, which gets the handle `st.len`, and insert it before `at_` in the parent. -/
def St.add (st : St) (x : Env) (at_ : Option Nat) (k : NK) : St :=
  { st with len := st.len + 1, kind := upd st.kind st.len k,
            kids := upd st.kids x.p (insB at_ st.len (st.kids x.p)), own := st.own ++ [(x.e, st.len)] }

/-- Claim a node: the container owns it. -/
def St.claim (st : St) (x : Env) (n : Nat) : St := { st with own := st.own ++ [(x.e, n)] }

/-- The text effect of an expression: it shows a state variable in the node `n`. -/
def St.bind (st : St) (x : Env) (n : Nat) (e : Ex) : St :=
  match e with
  | .lit _ => st
  | .cell c => { st with binds := st.binds ++ [(x.e, n, c)] }

/-- A new container in the container of `x`; its handle is `st.nextE`. -/
def St.cont (st : St) (x : Env) : St :=
  { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, x.e)] }

/-- Take nodes out of the tree. A node has at most one parent, so removing it from it is removing
    it from every list of children. -/
def St.detach (st : St) (ns : List Nat) : St :=
  { st with kids := fun q => (st.kids q).filter (fun n => !ns.contains n) }

mutual
/-- The nodes of a tree. -/
def deep : DT → List Nat
  | .el i _ ks => i :: deepL ks
  | .text i _ | .start i _ | .stop i | .other i => [i]
/-- The nodes of trees. -/
def deepL : List DT → List Nat
  | [] => []
  | t :: ts => deep t ++ deepL ts
end

/-- The containers under `r`, `r` included, in the order of their creation: a container is made in
    one that exists. -/
def desc (conts : List (Nat × Nat)) (r : Nat) : List Nat :=
  conts.foldl (fun D c => if D.contains c.2 then D ++ [c.1] else D) [r]

/-- DestroyEffect of the container `r`: everything made in it and in the containers under it is
    undone (api.mount.throw, api.mount.throw-cleanup, api.hydrate.recover-cleanup): the nodes are
    removed, the text effects and callbacks do not run any more, the listeners are removed from
    their targets, and content that waits is given up. -/
def St.destroy (st : St) (r : Nat) : St :=
  let D := desc st.conts r
  { st.detach ((st.own.filter (fun o => D.contains o.1)).map (·.2)) with
    conts := st.conts.filter (fun c => !D.contains c.1)
    own := st.own.filter (fun o => !D.contains o.1)
    binds := st.binds.filter (fun o => !D.contains o.1)
    lis := st.lis.filter (fun o => !D.contains o.1)
    queue := st.queue.filter (fun o => !D.contains o.1)
    tasks := st.tasks.filter (fun o => !D.contains o.1) }

/-! ## Instantiation -/

/-- Why an instantiation stops: a hydration mismatch, which no boundary takes
    (sec-hydration-mismatch), or an exception. -/
inductive Fail where
  | mismatch
  | exc (e : Exc)
deriving Repr, DecidableEq, Inhabited

/-- The state after an instantiation, also after a failure, and the rest of the cursor or the
    failure. -/
abbrev R := St × Except Fail Cur

/-- The next step, unless the last one failed. -/
def R.next (r : R) (f : Cur → St → R) : R :=
  match r with
  | (st, .ok c) => f c st
  | (st, .error e) => (st, .error e)

/-- The code of the warning of a hydration mismatch (hydrate.mismatch.warning). -/
def hm : String := "hydration_mismatch"

/-- Detect a hydration mismatch: the warning, then the failure (hydrate.mismatch.warning,
    sec-hydrateroot step 3). -/
def mism (st : St) : R := ({ st with warns := st.warns ++ [hm] }, .error .mismatch)

/-- The nodes up to the closing marker of the current block (`d` blocks deep), that marker, and
    the nodes after it. -/
def skip : Nat → List DT → Option (List DT × Nat × List DT)
  | _, [] => none
  | d, .start i b :: r => (skip (d + 1) r).map fun x => (.start i b :: x.1, x.2)
  | 0, .stop j :: r => some ([], j, r)
  | d + 1, .stop j :: r => (skip d r).map fun x => (.stop j :: x.1, x.2)
  | d, t :: r => (skip d r).map fun x => (t :: x.1, x.2)

/-- Where a node that has no server node is inserted: before the cursor, or at the end of the
    content. -/
def place (x : Env) : Cur → Option Nat
  | some (t :: _) => some t.id
  | _ => x.before

/-- The end of a block: the cursor must be at a closing marker (sec-blocks-hydration). -/
def close (x : Env) (r : R) : R :=
  r.next fun c st => match c with
    | some (.stop j :: r') => (st.claim x j, .ok (some r'))
    | none => (st, .ok none)
    | _ => mism st

/-- The error of duplicate keys (each.key.duplicate). -/
def dupKey : Exc := .svelte "each_key_duplicate"

/-- Whether the intro of an element is scheduled (sec-maybescheduleintro): the decision of the
    motion model for an `in:` directive. -/
def plays (x : Env) (g : Bool) : Bool :=
  SvelteRender.Motion.schedulesIntro x.intro ⟨true, false, g, 0⟩ x.inner

/-- Schedule the intro of an element, if it has one that plays. -/
def St.sched (st : St) (x : Env) (tag : String) (tr : Option Bool) : St :=
  match tr with
  | some g => if plays x g then { st with queue := st.queue ++ [(x.e, .intro tag)] } else st
  | none => st

/-- The content of a `failed` snippet, created before `at_` (sec-boundaryfail). Simplification: it
    is created at once, not in a boundary task. -/
def St.failed (st : St) (x : Env) (at_ : Option Nat) (f : String) : St :=
  (st.add x at_ (.el "em")).add { x with p := st.len } none (.text f)

mutual
/-- Instantiate a node of a template (sec-instantiatefragment, sec-hydrateroot): with the cursor
    none, nodes are created in the parent `x.p`; with a cursor, its nodes are claimed. -/
def inst (x : Env) : Tm → Cur → St → R
  | .text e, c, st =>
    match c with
    | some (.text i _ :: r) =>
      ((({ st with kind := upd st.kind i (.text (e.val st.cells)) } : St).claim x i).bind x i e, .ok (some r))
    | c => ((st.add x (place x c) (.text (e.val st.cells))).bind x st.len e, .ok c)
  | .html s, c, st =>
    match c with
    | none => (st.add x x.before (.text s), .ok none)
    | some (.start i 0 :: r) =>
      match skip 0 r with
      | some (S, j, r') =>
        let same := match S with
          | [.text _ s'] => s' == s
          | _ => false
        let st := (st.claim x i).claim x j
        ({ st with own := st.own ++ (deepL S).map (x.e, ·),
                   warns := st.warns ++ if x.dev && !same then ["hydration_html_changed"] else [] },
          .ok (some r'))
      | none => mism st
    | _ => mism st
  | .el tag tr kids, c, st =>
    match c with
    | none =>
      (instL { x with p := st.len, before := none } kids none
        ((st.add x x.before (.el tag)).sched x tag tr)).next fun _ st => (st, .ok none)
    | some (.el i _ S :: r) =>
      (instL { x with p := i, before := none } kids (some S) ((st.claim x i).sched x tag tr)).next
        fun c st => match c with
          | some [] => (st, .ok (some r))
          | _ => mism st
    | _ => mism st
  | .on g t h, c, st => ({ st with lis := st.lis ++ [(x.e, g, t, h)] }, .ok c)
  | .eff h, c, st => ({ st with queue := st.queue ++ [(x.e, .user h)] }, .ok c)
  | .say s, c, st => ({ st with log := st.log ++ [s] }, .ok c)
  | .throws e, _, st => (st, .error (.exc e))
  | .keys ks, c, st => if ks.Nodup then (st, .ok c) else (st, .error (.exc dupKey))
  | .block b kids, c, st =>
    match c with
    | none => instL { x with e := st.nextE, inner := some false } kids none (st.cont x)
    | some (.start i b' :: r) =>
      if b' = b then
        close x (instL { x with e := st.nextE, inner := some false } kids (some r) ((st.claim x i).cont x))
      else
        match skip 0 r with
        | some (S, j, r') =>
          (instL { x with e := st.nextE, inner := some false, before := some j } kids none
            ((((st.claim x i).claim x j).detach (deepL S)).cont x)).next fun _ st => (st, .ok (some r'))
        | none => mism st
    | _ => mism st
  | .comp kids, c, st => instL x kids c st
  | .bound kids f, c, st =>
    match c with
    | none =>
      match instL { x with e := st.nextE } kids none (st.cont x) with
      | (st', .error (.exc _)) => ((st'.destroy st.nextE).failed x x.before f, .ok none)
      | r => r
    | some (.start i 0 :: r) =>
      match instL { x with e := st.nextE } kids (some r) ((st.claim x i).cont x) with
      | (st', .error (.exc _)) =>
        match skip 0 r with
        | some (S, j, r') =>
          ((((st'.destroy st.nextE).detach (deepL S)).claim x j).failed x (some j) f, .ok (some r'))
        | none => mism st'
      | r => close x r
    | _ => mism st
  | .wait a b, c, st =>
    match c with
    | none =>
      let st' := st.add x x.before .stop
      ({ st' with tasks := st'.tasks ++ [(x.e, ⟨{ x with before := some st.len }, none, a, b⟩)] }, .ok none)
    | some (.start i 0 :: r) =>
      match skip 0 r with
      | some (S, j, r') =>
        let st := (st.claim x i).claim x j
        ({ st with own := st.own ++ (deepL S).map (x.e, ·),
                   tasks := st.tasks ++ [(x.e, ⟨{ x with before := some j }, some S, a, b⟩)] }, .ok (some r'))
      | none => mism st
    | _ => mism st

/-- Instantiate the nodes of a fragment, in order. -/
def instL (x : Env) : List Tm → Cur → St → R
  | [], c, st => (st, .ok c)
  | t :: ts, c, st => (inst x t c st).next fun c st => instL x ts c st
end

/-! ## mount and hydrate -/

/-- The options that matter here: IntrosEnabled for the call, and development mode. -/
structure Mode where
  intro : Bool := true
  dev : Bool := false

/-- A root container, which is its own parent. -/
def St.root (st : St) : St := { st with nextE := st.nextE + 1, conts := st.conts ++ [(st.nextE, st.nextE)] }

/-- `mount(component, options)` (sec-mount) into the target `p` before its child `before`: the root
    container of the new instance, which stands for its exports object, or the exception. When the
    instantiation fails, the root container is destroyed. -/
def mount (m : Mode) (p : Nat) (before : Option Nat) (b : List Tm) (st : St) : St × Except Exc Nat :=
  match instL ⟨p, st.nextE, before, m.intro, m.dev, none⟩ b none st.root with
  | (st', .ok _) => (st', .ok st.nextE)
  | (st', .error (.exc e)) => (st'.destroy st.nextE, .error e)
  | (st', .error .mismatch) => (st'.destroy st.nextE, .error (.svelte hm))

/-- The tree at a node, read to the depth `f`. -/
def snap (st : St) : Nat → Nat → DT
  | 0, i => .other i
  | f + 1, i =>
    match st.kind i with
    | .text s => .text i s
    | .el tag => .el i tag ((st.kids i).map (snap st f))
    | .start b => .start i b
    | .stop => .stop i
    | .other => .other i

/-- The trees of the children of a node. -/
def children (st : St) (p : Nat) : List DT := (st.kids p).map (snap st st.len)

/-- The nodes after the first start marker of a root (sec-hydrate step 2). -/
def findStart : List DT → Option (List DT)
  | [] => none
  | .start _ 0 :: r => some r
  | _ :: r => findStart r

/-- HydrateRoot (sec-hydrateroot) over the nodes `S` after the start marker: the content must be
    followed by an end marker (hydrate.mismatch.trailing). -/
def hydrateRoot (m : Mode) (p : Nat) (a : List Tm) (S : List DT) (st : St) : R :=
  (instL ⟨p, st.nextE, none, m.intro, m.dev, none⟩ a (some S) st.root).next fun c st => match c with
    | some (.stop j :: r) => (st, .ok (some (.stop j :: r)))
    | _ => mism st

/-- Remove the first child until there is none (sec-hydrate step 8). -/
def clear (p : Nat) : Nat → St → St
  | 0, st => st
  | n + 1, st => match st.kids p with
    | [] => st
    | k :: _ => clear p n (st.detach [k])

/-- Steps 7 to 9 of sec-hydrate: `hydration_failed`, or the component `b` mounted in the emptied
    target. -/
def recover (m : Mode) (rec : Option Bool) (p : Nat) (b : List Tm) (st : St) : St × Except Exc Nat :=
  if rec = some false then (st, .error (.svelte "hydration_failed"))
  else mount m p none b (clear p (st.kids p).length st)

/-- `hydrate(component, options)` (sec-hydrate) on the target `p`: `intro` and `rec` are the options
    `intro` and `recover`; `a` is the component as it is instantiated the first time, `b` as it is
    mounted after a failure. A failed HydrateRoot destroys its root container. -/
def hydrate (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : St) :
    St × Except Exc Nat :=
  let m : Mode := ⟨intro.getD false, dev⟩
  match findStart (children st p) with
  | none => recover m rec p b st
  | some S =>
    match hydrateRoot m p a S st with
    | (st', .ok _) => (st', .ok st.nextE)
    | (st', .error (.exc (.svelte code))) => (st'.destroy st.nextE, .error (.svelte code))
    | (st', .error _) => recover m rec p b (st'.destroy st.nextE)

/-! ## Later: async work, flushes, updates, events -/

/-- What an exception of waiting content becomes: it is reported (the boundaries around the content
    are not modelled here). -/
def uncaught (e : Exc) (st : St) : St :=
  { st with log := st.log ++ ["uncaught " ++ match e with | .user v => v | .svelte c => c] }

/-- Create waiting content in a container of its own before the end of its place. -/
def create (x : Env) (b : List Tm) (st : St) : St :=
  match instL { x with e := st.nextE } b none (st.cont x) with
  | (st', .ok _) => st'
  | (st', .error (.exc e)) => uncaught e (st'.destroy st.nextE)
  | (st', .error .mismatch) => st'.destroy st.nextE

/-- Hydrate the server nodes `S` of the waiting content `t` in a container of its own: the content
    must claim all of them. -/
def claimTask (t : Task) (S : List DT) (st : St) : R :=
  (instL { t.env with e := st.nextE } t.first (some S) (st.cont t.env)).next fun c st => match c with
    | some [] => (st, .ok (some []))
    | _ => mism st

/-- The async work of the content `t`, made in the container `o`, has settled: the content is
    instantiated in a container of its own, by claiming its server nodes when it is hydrated.
    When that fails with a hydration mismatch (api.hydrate.mismatch-async), that container is
    destroyed, the server nodes of the content are removed, and the content is created. Nothing
    happens when the content was given up in the meantime. -/
def settle (o : Nat) (t : Task) (st : St) : St :=
  if st.conts.any (fun c => c.1 == o) then
    match t.cur with
    | none => create t.env t.first st
    | some S =>
      match claimTask t S st with
      | (st', .ok _) => st'
      | (st', .error (.exc e)) => uncaught e (st'.destroy st.nextE)
      | (st', .error .mismatch) => create t.env t.again ((st'.destroy st.nextE).detach (deepL S))
  else st

/-- The first waiting content settles, `n` times; content that is made then waits after the
    others. -/
def settleAll : Nat → St → St
  | 0, st => st
  | n + 1, st => match st.tasks with
    | [] => st
    | (o, t) :: r => settleAll n (settle o t { st with tasks := r })

/-- The flush: the callbacks and intros that wait run, in the order in which they were made. -/
def flush (st : St) : St × List Q := ({ st with queue := [] }, st.queue.map (·.2))

/-- Assign a state variable, and the flush: each text effect that reads it runs and writes the new
    value in its node. -/
def assign (c v : String) (st : St) : St :=
  { st with cells := fun k => if k = c then v else st.cells k,
            kind := fun n => match st.kind n with
              | .text s => .text (if st.binds.any (fun b => b.2.1 == n && b.2.2 == c) then v else s)
              | k => k }

/-- How many text effects an assignment of `c` runs. -/
def evals (c : String) (st : St) : Nat := (st.binds.filter (fun b => b.2.2 == c)).length

/-- An event on a global target: the handlers that run, in the order of their registration. -/
def dispatch (g : Glob) (type : String) (st : St) : List String :=
  (st.lis.filter (fun l => l.2.1 == g && l.2.2.1 == type)).map (·.2.2.2)

end SvelteSSR.Pkg18SsrHydration04
