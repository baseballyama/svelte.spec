/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: the exports object, the options of `hydrate`
  and the misuse of the class API (sec-api-hydrate, sec-imperative-api-misuse).

  The model of `mount` and `hydrate` in this file has what the core language of `SvelteRender`
  leaves out and these requirements speak about:

  * component instances with a state of their own, and their instance exports objects
    (sec-component-instance-exports), made by the compiled component: a property for each export,
    which reads and writes the binding of that instance, and, for a component compiled in
    development mode without `compatibility.componentApi: 4`, the methods `$set`, `$on` and
    `$destroy`;
  * the options `props`, `context` and `transformError` (sec-mount, sec-hydrate);
  * instance scripts that call `setContext`, that throw at some attempts only (so that an error may
    happen during hydration and not on the server, or not when `hydrate` mounts again), and that
    call a component with `new`;
  * error boundaries. An error of the content is taken by the nearest boundary that has `onerror`
    or `failed`; the boundary task that calls `transformError`, `onerror` and the `failed` snippet
    runs later (`settle`). Its steps are those of `SvelteRender.Comp.bHandle`
    (sec-boundaryhandleerrornow).

  One function, `inst`, instantiates a template both for `mount` (it creates nodes) and for
  `hydrate` (it claims the nodes of the target from a cursor). `hydrate` is the algorithm
  `Api.hydrateApi` of sec-hydrate over it. The proofs are in `Pkg18SsrHydration06Proofs.lean`.
-/
import SvelteSSR.FullApi
import SvelteRender.ComponentsMisc

namespace SvelteSSR.Pkg18SsrHydration06

open SvelteRender.Comp (CMap cset cget inherit ctxMap TF OnErr BEv BRec bHandle)

set_option autoImplicit false

/-! ## Components -/

/-- The compile options of a component that matter here: development mode, and whether
    `compatibility.componentApi` is 4 (sec-compile-options). -/
structure Fl where
  dev : Bool := false
  api4 : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- An exception: a value thrown by user code, or a Svelte runtime error with its code. -/
abbrev Er (V : Type) := Api.Exc V

/-- An expression: a value, a prop, a state variable of the instance that is exported, or
    `getContext(k)`. -/
inductive Ex (V : Type) where
  | lit (v : V)
  | prop (n : String)
  | st (n : String)
  | ctx (k : String)
deriving Repr

/-- A statement of an instance script: `setContext(k, e)`; a `throw` that happens at the listed
    attempts to instantiate the root (0 is the first); `new C(...)` with a component `C`
    (api.misuse.new). -/
inductive Stm (V : Type) where
  | setCtx (k : String) (e : Ex V)
  | throws (attempts : List Nat) (v : V)
  | construct (fl : Fl)
deriving Repr

/-- A node of a `failed` snippet: a text, the first argument of the snippet, an element. -/
inductive Ft where
  | text (s : String)
  | err
  | el (tag : String) (kids : List Ft)
deriving Repr

/-- A template: a text run with one expression; an element; a component element with its props,
    the exported state variables of the component with their initial values, its instance script,
    its template and its `bind:this`; a boundary with what its `onerror` does and its `failed`
    snippet. -/
inductive Tm (V : Type) where
  | text (e : Ex V)
  | el (tag : String) (kids : List (Tm V))
  | comp (fl : Fl) (props exports : List (String × Ex V)) (script : List (Stm V))
      (body : List (Tm V)) (this : Option String)
  | boundary (oe : OnErr (Er V)) (failed : Option (List Ft)) (body : List (Tm V))

/-- The root component. -/
structure Root (V : Type) where
  fl : Fl
  exports : List (String × Ex V)
  script : List (Stm V)
  body : List (Tm V)

/-! ## Exports objects -/

/-- A property of an exports object: the binding of an export (sec-component-instance-exports); a
    method that throws `component_api_changed` (api.misuse.legacy-methods); a method of
    `compatibility.componentApi: 4` (legacy.api.v4.mount). -/
inductive PV where
  | binding
  | changed
  | v4
deriving Repr, DecidableEq

/-- An instance exports object: its identity, which is that of its instance (each instance has an
    object of its own, component.instance.exports-object), and its properties in the order of their
    definition. -/
structure Obj where
  id : Nat
  props : List (String × PV)
deriving Repr, DecidableEq

/-- The three methods of the class API (api.misuse.legacy-methods). -/
def legacyNames : List String := ["$set", "$on", "$destroy"]

/-- The exports object that a component makes for the instance `iid`: in development mode without
    `compatibility.componentApi: 4`, the three methods first; then its exports; with
    `compatibility.componentApi: 4`, `$set` and `$on` (legacy.api.v4.mount). -/
def mkObj (fl : Fl) (iid : Nat) (names : List String) : Obj :=
  { id := iid,
    props := (if fl.dev && !fl.api4 then legacyNames.map (·, .changed) else []) ++
      names.map (·, .binding) ++ (if fl.api4 then [("$set", .v4), ("$on", .v4)] else []) }

/-- The property `k` of an object: the last definition wins. -/
def Obj.get (o : Obj) (k : String) : Option PV := o.props.reverse.lookup k

/-- What calling a property of an exports object does, for the class API. -/
inductive CallRes where
  | notDefined
  | threw (code : String)
  | user
  | v4
deriving Repr, DecidableEq

/-- `obj[k](...)`: a method of api.misuse.legacy-methods throws `component_api_changed`. -/
def Obj.call (o : Obj) (k : String) : CallRes :=
  match o.get k with
  | none => .notDefined
  | some .changed => .threw "component_api_changed"
  | some .binding => .user
  | some .v4 => .v4

/-! ## The DOM, instances, the state -/

/-- A node of the target: a text, an element, the opening or the closing marker of the root or of a
    boundary (sec-hydration-markers). -/
inductive DN where
  | text (id : Nat) (s : String)
  | el (id : Nat) (tag : String) (kids : List DN)
  | openB (id : Nat)
  | closeB (id : Nat)
deriving Repr

/-- What an expression of the template reads at each update: a value that does not change, or the
    state variable `n` of the instance `i`. -/
inductive Rd (V : Type) where
  | const (v : V)
  | cell (i : Nat) (n : String)
deriving Repr

/-- The state of a boundary (sec-svelte-boundary): it shows its content; it has taken an error and
    its boundary task is queued; the task has run. -/
inductive BSt (V : Type) where
  | content
  | caught (e : Er V)
  | done

/-- An instantiated template: texts and elements with the identity of their node, component
    instances with their exports object, boundaries, and the texts of a `failed` snippet. -/
inductive IT (V : Type) where
  | text (id : Nat) (r : Rd V)
  | lit (id : Nat) (s : String)
  | el (id : Nat) (tag : String) (kids : List (IT V))
  | comp (iid : Nat) (fl : Fl) (obj : Obj) (this : Option String) (kids : List (IT V))
  | boundary (st : BSt V) (oe : OnErr (Er V)) (failed : Option (List Ft)) (kids : List (IT V))

/-- The state of the runtime: the next instance, the next node to create, and the values of the
    state variables of the instances. -/
structure S (V : Type) where
  nextI : Nat := 0
  nextN : Nat := 0
  cells : List ((Nat × String) × V) := []

/-- What does not change during one instantiation of the root: the value `undefined`, and the
    number of the attempt. -/
structure Env (V : Type) where
  undef : V
  attempt : Nat

/-- The options that `mount` and `hydrate` share (sec-imperative-api-summary). -/
structure Opts (V : Type) where
  props : List (String × V) := []
  context : Option (CMap String V) := none
  transformError : Option (Er V → TF (Er V)) := none

/-- Why an instantiation stops: a hydration mismatch, which no boundary takes
    (sec-hydration-mismatch), or an exception. -/
inductive Fail (V : Type) where
  | mismatch
  | err (e : Er V)

/-- A result, with the state after it, also after a failure. -/
abbrev Res (V α : Type) := S V × Except (Fail V) α

/-- The cursor: none when nodes are created, otherwise the nodes not yet claimed among the
    siblings (sec-hydrateroot). -/
abbrev Cur := Option (List DN)

variable {V : Type}

/-- Sequence. -/
def bindR {α β : Type} (x : Res V α) (f : α → S V → Res V β) : Res V β :=
  match x with
  | (s, .ok a) => f a s
  | (s, .error e) => (s, .error e)

/-- The result of the content of a boundary (sec-boundaryhandleerror): an exception is given to
    `h` when the boundary is able to handle errors; a hydration mismatch always propagates. -/
def catchR {α β : Type} (x : Res V α) (able : Bool) (f : α → S V → Res V β) (h : Er V → S V → Res V β) :
    Res V β :=
  match x with
  | (s, .ok a) => f a s
  | (s, .error .mismatch) => (s, .error .mismatch)
  | (s, .error (.err e)) => if able then h e s else (s, .error (.err e))

/-- The value that a text or an attribute reads now. -/
def Rd.val (undef : V) (cells : List ((Nat × String) × V)) : Rd V → V
  | .const v => v
  | .cell i n => (cells.lookup (i, n)).getD undef

/-- What an expression reads, in the instance `self` with the props `ps` and the visible context
    entries `cm` (sec-props-rune, sec-getcontext). -/
def rdOf (undef : V) (ps : List (String × Rd V)) (cm : CMap String V) (self : Nat) : Ex V → Rd V
  | .lit v => .const v
  | .prop n => (ps.lookup n).getD (.const undef)
  | .st n => .cell self n
  | .ctx k => .const ((cget k cm).getD undef)

/-- What a component does first with `new.target` (sec-imperative-api-misuse, api.misuse.new):
    compiled in development mode without `compatibility.componentApi: 4`, it throws when it is
    called with `new`. -/
def checkTarget (fl : Fl) (newTarget : Bool) : Option String :=
  if fl.dev && !fl.api4 && newTarget then some "component_api_invalid_new" else none

/-- The statements of an instance script (sec-instantiatecomponent step 4.a) with the inherited
    context entries `inh` and the map `own` of the instance: the map after them, or the exception.
    A `new` that does not throw makes another tree, which is not part of this one
    (legacy.api.v4.new; in production mode it is implementation-defined). -/
def runScript (env : Env V) (cells : List ((Nat × String) × V)) (ps : List (String × Rd V)) (self : Nat)
    (inh : CMap String V) : Option (CMap String V) → List (Stm V) → Except (Er V) (Option (CMap String V))
  | own, [] => .ok own
  | own, .setCtx k e :: ss =>
    runScript env cells ps self inh
      (some (cset k ((rdOf env.undef ps (ctxMap inh own) self e).val env.undef cells) (ctxMap inh own))) ss
  | own, .throws at_ v :: ss =>
    if env.attempt ∈ at_ then .error (.user v) else runScript env cells ps self inh own ss
  | own, .construct fl :: ss =>
    match checkTarget fl true with
    | some code => .error (.svelte code)
    | none => runScript env cells ps self inh own ss

/-- The siblings after the closing marker that ends the current boundary (`d` boundaries deep). -/
def skip : Nat → List DN → Option (List DN)
  | _, [] => none
  | d, .openB _ :: rest => skip (d + 1) rest
  | 0, .closeB _ :: rest => some rest
  | d + 1, .closeB _ :: rest => skip d rest
  | d, _ :: rest => skip d rest

/-- Whether a boundary takes an error (svelte-boundary.able): it has `onerror` or `failed`. -/
def able (oe : OnErr (Er V)) (failed : Option (List Ft)) : Bool :=
  failed.isSome || match oe with
    | .absent => false
    | _ => true

mutual
/-- Instantiate a node of a template (sec-instantiatefragment, sec-instantiatecomponent) in the
    component contexts `chain`, in the instance `self` with the props `ps`: with the cursor none,
    nodes are created; with a cursor, the nodes of the target are claimed
    (sec-hydration-repairs, sec-blocks-hydration). -/
def inst (env : Env V) (chain : List (Option (CMap String V))) (ps : List (String × Rd V)) (self : Nat) :
    Tm V → Cur → S V → Res V (IT V × Cur)
  | .text e, c, s =>
    let r := rdOf env.undef ps (inherit chain) self e
    match c with
    | some (.text i _ :: rest) => (s, .ok (.text i r, some rest))
    | _ => ({ s with nextN := s.nextN + 1 }, .ok (.text s.nextN r, c))
  | .el tag kids, c, s =>
    match c with
    | none => bindR (instL env chain ps self kids none { s with nextN := s.nextN + 1 })
        fun a s' => (s', .ok (.el s.nextN tag a.1, none))
    | some (.el i t ks :: rest) =>
      if t = tag then
        bindR (instL env chain ps self kids (some ks) s) fun a s' =>
          match a.2 with
          | some [] => (s', .ok (.el i tag a.1, some rest))
          | _ => (s', .error .mismatch)
      else (s, .error .mismatch)
    | _ => (s, .error .mismatch)
  | .comp fl props exports script body this, c, s =>
    let iid := s.nextI
    let s1 := { s with nextI := s.nextI + 1 }
    match checkTarget fl false with
    | some code => (s1, .error (.err (.svelte code)))
    | none =>
      let ps' := props.map fun p => (p.1, rdOf env.undef ps (inherit chain) self p.2)
      match runScript env s1.cells ps' iid (inherit chain) none script with
      | .error e => (s1, .error (.err e))
      | .ok own =>
        let cells' := exports.map fun p =>
          ((iid, p.1), (rdOf env.undef ps' (inherit (own :: chain)) iid p.2).val env.undef s1.cells)
        bindR (instL env (own :: chain) ps' iid body c { s1 with cells := cells' ++ s1.cells })
          fun a s' => (s', .ok (.comp iid fl (mkObj fl iid (exports.map (·.1))) this a.1, a.2))
  | .boundary oe failed body, c, s =>
    match c with
    | none => catchR (instL env chain ps self body none s) (able oe failed)
        (fun a s' => (s', .ok (.boundary .content oe failed a.1, none)))
        (fun e s' => (s', .ok (.boundary (.caught e) oe failed [], none)))
    | some (.openB _ :: rest) => catchR (instL env chain ps self body (some rest) s) (able oe failed)
        (fun a s' => match a.2 with
          | some (.closeB _ :: rest') => (s', .ok (.boundary .content oe failed a.1, some rest'))
          | _ => (s', .error .mismatch))
        (fun e s' => match skip 0 rest with
          | some rest' => (s', .ok (.boundary (.caught e) oe failed [], some rest'))
          | none => (s', .error .mismatch))
    | _ => (s, .error .mismatch)

/-- Instantiate the nodes of a fragment, in order. -/
def instL (env : Env V) (chain : List (Option (CMap String V))) (ps : List (String × Rd V)) (self : Nat) :
    List (Tm V) → Cur → S V → Res V (List (IT V) × Cur)
  | [], c, s => (s, .ok ([], c))
  | t :: ts, c, s =>
    bindR (inst env chain ps self t c s) fun a s1 =>
      bindR (instL env chain ps self ts a.2 s1) fun b s2 => (s2, .ok (a.1 :: b.1, b.2))
end

/-! ## mount and hydrate -/

/-- A mounted or hydrated root (sec-mount, sec-hydrate): the object that the call returned, the
    root instance, the state of the runtime, and the nodes of the target before and after the
    instance. -/
structure App (V : Type) where
  ret : Obj
  root : IT V
  s : S V
  before : List DN := []
  after : List DN := []
  attempt : Nat := 0

/-- The exports object of an instance: what the component function returns. -/
def IT.obj : IT V → Obj
  | .comp _ _ o _ _ => o
  | _ => ⟨0, []⟩

/-- InstantiateComponent of the root in a new root context (sec-mount step 2). -/
def instRoot (env : Env V) (o : Opts V) (r : Root V) (c : Cur) (s : S V) : Res V (IT V × Cur) :=
  inst env [o.context] [] 0
    (.comp r.fl (o.props.map fun p => (p.1, .lit p.2)) r.exports r.script r.body none) c s

/-- `mount(component, options)` into an empty target (sec-mount). -/
def mountApp (env : Env V) (o : Opts V) (r : Root V) (s : S V) : Except (Er V) (App V) :=
  match instRoot env o r none s with
  | (s', .ok a) => .ok { ret := a.1.obj, root := a.1, s := s', attempt := env.attempt }
  | (_, .error (.err e)) => .error e
  | (_, .error .mismatch) => .error (.svelte "hydration_mismatch")

/-- The nodes before the first opening marker of the target, and after it (sec-hydrate step 2). -/
def findStart : List DN → Option (List DN × List DN)
  | [] => none
  | .openB i :: rest => some ([.openB i], rest)
  | n :: rest => (findStart rest).map fun r => (n :: r.1, r.2)

/-- What HydrateRoot does (sec-hydrateroot), for the algorithm of sec-hydrate: the content must be
    followed by the closing marker of the root. -/
def hydrateRoot (env : Env V) (before : List DN) : Res V (IT V × Cur) → Api.HRoot (App V) V
  | (s', .ok (t, some (.closeB i :: after))) =>
    .ok { ret := t.obj, root := t, s := s', before := before, after := .closeB i :: after,
          attempt := env.attempt }
  | (_, .ok _) => .mismatch
  | (_, .error .mismatch) => .mismatch
  | (_, .error (.err (.user e))) => .user e
  | (_, .error (.err (.svelte code))) => .svelte code

/-- `hydrate(component, options)` (sec-hydrate) over the children `target` of the target: the
    algorithm `Api.hydrateApi`. When it mounts the component, the target is empty, the attempt is
    the next one, and the state is the one that the failed attempt left. -/
def hydrate (env : Env V) (o : Opts V) (recover intro : Option Bool) (r : Root V) (target : List DN)
    (s : S V) : Api.HOut (App V) V :=
  match findStart target with
  | none => Api.hydrateApi recover intro false .mismatch fun _ => mountApp env o r s
  | some (before, rest) =>
    let x := instRoot env o r (some rest) s
    Api.hydrateApi recover intro true (hydrateRoot env before x) fun _ =>
      mountApp { env with attempt := env.attempt + 1 } o r x.1

/-! ## The boundary tasks -/

/-- `[[TransformError]]` of every boundary of the tree (sec-boundaryhandleerrornow step 3.b): the
    option, or the identity. -/
def transform (o : Opts V) (e : Er V) : TF (Er V) :=
  match o.transformError with
  | some f => f e
  | none => .value e

/-- The steps of the boundary task for the error `e` (sec-boundaryhandleerrornow, sec-boundaryfail),
    with the first reset function numbered 0. -/
def taskEvents (o : Opts V) (oe : OnErr (Er V)) (failed : Option (List Ft)) (e : Er V) : List (BEv (Er V)) :=
  (bHandle (.svelte "svelte_boundary_reset_onerror") ⟨false, 0, []⟩ true failed.isSome (transform o e) oe e).2

/-- The value with which the task renders the `failed` snippet, if it does. -/
def failedArg : List (BEv (Er V)) → Option (Er V)
  | [] => none
  | .failed v _ :: _ => some v
  | _ :: es => failedArg es

mutual
/-- The content of a `failed` snippet called with the error that `shown` writes. -/
def ftNode (shown : String) : Ft → Nat → IT V × Nat
  | .text t, n => (.lit n t, n + 1)
  | .err, n => (.lit n shown, n + 1)
  | .el tag kids, n =>
    let r := ftList shown kids (n + 1)
    (.el n tag r.1, r.2)
/-- `ftNode` of each node. -/
def ftList (shown : String) : List Ft → Nat → List (IT V) × Nat
  | [], n => ([], n)
  | f :: fs, n =>
    let a := ftNode shown f n
    let b := ftList shown fs a.2
    (a.1 :: b.1, b.2)
end

mutual
/-- Run the boundary tasks of an instance in the order in which they were queued: the instance
    after them, the next node, and the steps. -/
def settleT (o : Opts V) (showE : Er V → String) : IT V → Nat → IT V × Nat × List (BEv (Er V))
  | .el id tag kids, n =>
    let r := settleL o showE kids n
    (.el id tag r.1, r.2)
  | .comp i fl obj this kids, n =>
    let r := settleL o showE kids n
    (.comp i fl obj this r.1, r.2)
  | .boundary (.caught e) oe failed _, n =>
    let evs := taskEvents o oe failed e
    match failedArg evs, failed with
    | some v, some f =>
      let r := ftList (showE v) f n
      (.boundary .done oe failed r.1, r.2, evs)
    | _, _ => (.boundary .done oe failed [], n, evs)
  | .boundary .content oe failed kids, n =>
    let r := settleL o showE kids n
    (.boundary .content oe failed r.1, r.2)
  | .boundary .done oe failed kids, n => (.boundary .done oe failed kids, n, [])
  | .text id r, n => (.text id r, n, [])
  | .lit id s, n => (.lit id s, n, [])
/-- `settleT` of each instance, in order. -/
def settleL (o : Opts V) (showE : Er V → String) : List (IT V) → Nat → List (IT V) × Nat × List (BEv (Er V))
  | [], n => ([], n, [])
  | t :: ts, n =>
    let a := settleT o showE t n
    let b := settleL o showE ts a.2.1
    (a.1 :: b.1, b.2.1, a.2.2 ++ b.2.2)
end

/-- The boundary tasks of a root, with the steps that they performed. -/
def settle (o : Opts V) (showE : Er V → String) (x : App V) : App V × List (BEv (Er V)) :=
  let r := settleT o showE x.root x.s.nextN
  ({ x with root := r.1, s := { x.s with nextN := r.2.1 } }, r.2.2)

/-! ## Use of the exports objects -/

/-- `obj[k]` for an export (source.interface.instance-export-value). -/
def readP (undef : V) (x : App V) (obj : Obj) (k : String) : Option V :=
  match obj.get k with
  | some .binding => some ((Rd.cell obj.id k).val undef x.s.cells)
  | _ => none

/-- `obj[k] = v` for an export (source.interface.instance-export-assign-state), and the flush. -/
def setP (x : App V) (obj : Obj) (k : String) (v : V) : App V :=
  match obj.get k with
  | some .binding => { x with s := { x.s with cells := ((obj.id, k), v) :: x.s.cells } }
  | _ => x

mutual
/-- The component instances of a tree: identity, compile options, exports object, `bind:this`. -/
def comps : IT V → List (Nat × Fl × Obj × Option String)
  | .el _ _ kids => compsL kids
  | .comp i fl obj this kids => (i, fl, obj, this) :: compsL kids
  | .boundary _ _ _ kids => compsL kids
  | _ => []
/-- `comps` of each instance. -/
def compsL : List (IT V) → List (Nat × Fl × Obj × Option String)
  | [] => []
  | t :: ts => comps t ++ compsL ts
end

/-- The variables bound with `bind:this`, with their values (sec-component-bindings). -/
def refs (x : App V) : List (String × Obj) :=
  (comps x.root).filterMap fun c => c.2.2.2.map (·, c.2.2.1)

/-! ## The DOM that is shown -/

/-- A shown tree, without the identities of the nodes and without markers. -/
inductive HT where
  | text (s : String)
  | el (tag : String) (kids : List HT)
deriving Repr, BEq

mutual
/-- The DOM of an instance: every text shows the current value of what it reads. -/
def shown (rd : Rd V → String) : IT V → List HT
  | .text _ r => [.text (rd r)]
  | .lit _ s => [.text s]
  | .el _ tag kids => [.el tag (shownL rd kids)]
  | .comp _ _ _ _ kids => shownL rd kids
  | .boundary _ _ _ kids => shownL rd kids
/-- `shown` of each instance, in order. -/
def shownL (rd : Rd V → String) : List (IT V) → List HT
  | [] => []
  | t :: ts => shown rd t ++ shownL rd ts
end

/-- The DOM of the root now. -/
def App.dom (undef : V) (show_ : V → String) (x : App V) : List HT :=
  shown (fun r => show_ (r.val undef x.s.cells)) x.root

mutual
/-- The server output of an instance (sec-hydration-markers): the texts and elements, and the
    content of a boundary between its markers. An empty text has no node. -/
def srvN (rd : Rd V → String) : IT V → List DN
  | .text i r => if rd r = "" then [] else [.text i (rd r)]
  | .lit i s => [.text i s]
  | .el i tag kids => [.el i tag (srvL rd kids)]
  | .comp _ _ _ _ kids => srvL rd kids
  | .boundary _ _ _ kids => .openB 0 :: srvL rd kids ++ [.closeB 0]
/-- `srvN` of each instance. -/
def srvL (rd : Rd V → String) : List (IT V) → List DN
  | [] => []
  | t :: ts => srvN rd t ++ srvL rd ts
end

/-- The body of the server output of a root (sec-server-rendering). -/
def server (undef : V) (show_ : V → String) (x : App V) : List DN :=
  .openB 0 :: srvN (fun r => show_ (r.val undef x.s.cells)) x.root ++ [.closeB 0]

end SvelteSSR.Pkg18SsrHydration06
