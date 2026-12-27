/-
  Annex D.7 (SvelteSSR), package 15-components-11: components at every entry point. One interpreter runs a
  component on the client (`mount`, `hydrate`) and on the server (`render`), as the root of a tree or as
  the component of a static or dynamic component element, and mounted trees live on after it: flushes,
  changes of state, `unmount`.

  * `Code`: the programs, with component wrappers (component.function.wrapper), dynamic component elements
    whose component name expression has an effect (component.dynamic.server), the lifecycle functions
    (lifecycle.onmount.server) and calls of `mount`, `hydrate`, `unmount` (component.mount.server) and
    `render`, with the `context` option (context.mount-option). It is one inductive type for statements,
    templates and components; `isAct`, `isStmt`, `isTpl` and `isComp` say which programs are JavaScript
    and Svelte, and the command accepts only those.
  * `run`: the execution of code, on the client or on the server.
  * `visit`, `rounds`, `down`, `step`: the later life of the trees on the client.
  The component contexts are those of package 15-components-06 (sec-getcontextmap).
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteRender.Pkg15Components06Laws

namespace SvelteSSR.Pkg15Components11

open SvelteRender.Pkg15Components06 (Val Lit Ctx Rec Out mapSets outside)

/-! ## Programs -/

/-- An expression of a script or a template: a Number, a state variable of a module, the prop `p` of the
    instance, and a sum. -/
inductive Ex where
  | lit (n : Nat)
  | var (i : Nat)
  | prop
  | add (a b : Ex)
deriving DecidableEq

/-- The expression as an expression of the parent: a prop is a getter that evaluates the expression of the
    component element at each read (sec-attributepropdefinition). -/
def Ex.subst : Ex → Ex → Ex
  | .lit n, _ => .lit n
  | .var i, _ => .var i
  | .prop, p => p
  | .add a b, p => .add (a.subst p) (b.subst p)

/-- The value, for the values of the state variables. A `prop` does not occur in an expression that has been
    closed by `Ex.subst`. -/
def Ex.eval (vs : Nat → Nat) : Ex → Nat
  | .lit n => n
  | .var i => vs i
  | .prop => 0
  | .add a b => a.eval vs + b.eval vs

/-- The state variables that an evaluation reads. -/
def Ex.vars : Ex → List Nat
  | .var i => [i]
  | .add a b => a.vars ++ b.vars
  | _ => []

/-- A function of `svelte` for roots (sec-mount-functions, sec-hydrate). -/
inductive Fn where
  | mount
  | hydrate
  | unmount
deriving DecidableEq

/-- A lifecycle function, or the rune `$effect` (sec-lifecycle-functions, sec-effects). -/
inductive Hook where
  | onMount
  | onDestroy
  | effect
deriving DecidableEq

/-- Code. The numbers `l` label the entries of the log.
    * `skip`, `seq`: nothing, and one after the other;
    * `say l e`: `log('say', l, e)`; `get l k`: a call of `hasContext(k)` and of `getContext(k)`, and `all l` of
      `getAllContexts()`, with the results or the code of the error in the log; `set k v`: `setContext(k, v)`;
    * `api l f tried c e opt`: `f(c, { target, props: { p: e }, context: new Map(opt) })` for a function `f` of
      `svelte`, in a `try` statement that logs the code of the error if `tried`; the client then logs the
      export of the result;
    * `render l tried c e opt`: `render(c, { props, context }).body` of `svelte/server`, with the HTML in the log;
    * `reg h l fn`: `h(() => { log('called', h, l); fn })`;
    * `text n`, `live e`, `el k`: static text, an expression tag, an element with content;
    * `elem ref c e`: a static component element `<C p={e} />`, with `bind:this` if `ref` is given;
    * `dyn l i cs e`: a dynamic component element `<o.C p={e} />`. The getter `C` logs `l`, and its value is
      `cs n` at the evaluation number `n` of the getters with the counter `i`, so two evaluations differ;
    * `comp script body exp`: a component, which exports a function that returns `exp`;
    * `wrap w c`: the function `(...args) => { w; return c(...args); }` (component.function.wrapper);
    * `undef`, `null`: the values undefined and null of a component name expression. -/
inductive Code where
  | skip
  | seq (a b : Code)
  | say (l : Nat) (e : Ex)
  | get (l : Nat) (k : Lit)
  | all (l : Nat)
  | set (k v : Lit)
  | api (l : Nat) (f : Fn) (tried : Bool) (c : Code) (e : Ex) (opt : Option (List (Lit × Lit)))
  | render (l : Nat) (tried : Bool) (c : Code) (e : Ex) (opt : Option (List (Lit × Lit)))
  | reg (h : Hook) (l : Nat) (fn : Code)
  | text (n : Nat)
  | live (e : Ex)
  | el (k : Code)
  | elem (ref : Option Nat) (c : Code) (e : Ex)
  | dyn (l i : Nat) (cs : Nat → Code) (e : Ex)
  | comp (script body : Code) (exp : Option Ex)
  | wrap (w c : Code)
  | undef
  | null

/-- The code of a callback, with the props object of its instance. -/
def Code.close (p : Ex) : Code → Code
  | .seq a b => .seq (a.close p) (b.close p)
  | .wrap a b => .wrap (a.close p) (b.close p)
  | .say l e => .say l (e.subst p)
  | .api l f t c e opt => .api l f t c (e.subst p) opt
  | c => c

/-- Whether the value is undefined or null (component.dynamic.server). -/
def Code.nullish : Code → Bool
  | .undef | .null => true
  | _ => false

mutual
/-- Statements of a callback. -/
def Code.isAct : Code → Bool
  | .skip | .say _ _ | .get _ _ | .all _ => true
  | .seq a b => a.isAct && b.isAct
  | .api _ _ _ c _ _ => c.isComp
  | _ => false
/-- Statements of a script or of a wrapper function. -/
def Code.isStmt : Code → Bool
  | .skip | .say _ _ | .get _ _ | .all _ | .set _ _ => true
  | .seq a b => a.isStmt && b.isStmt
  | .api _ _ _ c _ _ | .render _ _ c _ _ => c.isComp
  | .reg _ _ fn => fn.isAct
  | _ => false
/-- Components: compiled components and their wrappers (sec-component-function). -/
def Code.isComp : Code → Bool
  | .comp s b _ => s.isStmt && b.isTpl
  | .wrap w c => w.isStmt && c.isComp
  | _ => false
/-- Template nodes. The values of a name expression are checked where the program is read. -/
def Code.isTpl : Code → Bool
  | .skip | .text _ | .live _ | .dyn _ _ _ _ => true
  | .seq a b => a.isTpl && b.isTpl
  | .el k => k.isTpl
  | .elem _ c _ => c.isComp
  | _ => false
end

/-! ## The state -/

/-- A callback that an instance has registered: the lifecycle function, its label, the component context that
    was current (sec-createeffect), its code, and whether the effect has run. -/
structure Job where
  h : Hook
  l : Nat
  ctx : Option Nat
  fn : Code
  ran : Bool := false

/-- What an instantiation leaves: nodes of the DOM or of the server output, and the effects among them, in
    the order of the effect tree. `comp` is a static component element with the exported expression of its
    instance; `slot` a dynamic component element; `tree l c ret k` a tree that the call `l` has mounted or
    rendered, with its root context `c`; `job j ts` an effect with the trees that its runs have mounted. -/
inductive Nd where
  | nil
  | seq (a b : Nd)
  | text (n : Nat)
  | live (e : Ex)
  | el (k : Nd)
  | comp (ref : Option Nat) (ret : Option Ex) (k : Nd)
  | slot (l : Nat) (k : Nd)
  | tree (l c : Nat) (ret : Option Ex) (k : Nd)
  | job (j : Job) (ts : Nd)

/-- The HTML without comments. A mounted tree is in the target of its call, not here. -/
def Nd.html (vs : Nat → Nat) : Nd → String
  | .seq a b => a.html vs ++ b.html vs
  | .text n => s!"t{n};"
  | .live e => s!"{e.eval vs};"
  | .el k => "<div>" ++ k.html vs ++ "</div>"
  | .comp _ _ k | .slot _ k => k.html vs
  | _ => ""

/-- An entry of the log. `called h l` is the start of a callback, `pick l` an evaluation of a component name
    expression, `err l c` a caught error, `ret l v` the value of the export of the root that the call `l` has
    returned, `html l s` the output of a `render` call. -/
inductive Ev where
  | say (l n : Nat)
  | got (l : Nat) (k : Lit) (h v : Out)
  | all (l : Nat) (r : Out)
  | called (h : Hook) (l : Nat)
  | pick (l : Nat)
  | err (l : Nat) (code : String)
  | ret (l : Nat) (v : Option Nat)
  | html (l : Nat) (s : String)

/-- The state. `own` has the callbacks that belong to the current component context and `cbs` those of the
    instances that are complete, in the order in which a render calls them (lifecycle.ondestroy.server);
    `out` is the output of the code that runs, and `ret` the export of the last instance. -/
structure St where
  x : Ctx := ⟨[], none, [], []⟩
  vars : Nat → Nat := fun _ => 0
  counts : Nat → Nat := fun _ => 0
  log : List Ev := []
  own : Nd := .nil
  cbs : Nd := .nil
  out : Nd := .nil
  ret : Option Ex := none

/-- One more entry of the log. -/
def St.emit (s : St) (e : Ev) : St := { s with log := s.log ++ [e] }

/-- One more node of the output. -/
def St.push (s : St) (n : Nd) : St := { s with out := .seq s.out n }

/-- How code ends: normally (`none`) or with the code of an exception, and the state. -/
abbrev Res := Option String × St

/-- One after the other; an exception skips the second. -/
def Res.andThen (r : Res) (f : St → Res) : Res :=
  match r with
  | (none, s) => f s
  | (some e, s) => (some e, s)

/-- A `try` statement that logs the code of the exception, or no `try` statement. -/
def Res.attempt (r : Res) (l : Nat) (tried : Bool) : Res :=
  match r with
  | (some e, s) => if tried then (none, s.emit (.err l e)) else (some e, s)
  | r => r

/-! ## Contexts and calls -/

/-- A new component context with the given [[Parent]] becomes current (sec-instantiatecomponent steps 1-3,
    sec-mount step 2.b, sec-rendercomponent step 3). -/
def enter (x : Ctx) (parent : Option Nat) (g : Option (List (Val × Val))) : Ctx :=
  { x with recs := x.recs ++ [⟨g, parent, g.map fun es => mapSets es []⟩], cur := some x.recs.length }

/-- The entries of a `context` option as values. -/
def entries (es : List (Lit × Lit)) : List (Val × Val) := es.map fun e => (e.1.val, e.2.val)

/-- The state in which `mount`, `hydrate` or `render` calls the component: the root context is current
    (sec-mount step 2.b, sec-rendercomponent step 3). -/
def openT (s : St) (parent : Option Nat) (opt : Option (List (Lit × Lit))) : St :=
  { s with x := enter s.x parent (opt.map entries), own := .nil, cbs := .nil, out := .nil, ret := none }

/-- The state after the call: the previous component context is current again, and the tree with its callbacks
    is a new node of the caller (sec-mount step 2.e, sec-rendercomponent step 8). -/
def closeT (l : Nat) (s t : St) : St :=
  { t with x := { t.x with cur := s.x.cur }, own := s.own, cbs := s.cbs, ret := s.ret
           out := .seq s.out (.tree l s.x.recs.length t.ret (.seq t.out t.own)) }

/-- `mount` and `hydrate` on the client return the exports of the root (component.mount.returns); the caller
    logs the exported value. The steps of `hydrate` that concern the component are those of `mount`
    (sec-hydrate): it differs in the nodes, which it adopts. -/
def mounted (l : Nat) (s : St) (r : Res) : Res :=
  (r.1, (closeT l s r.2).emit (.ret l (r.2.ret.map (·.eval r.2.vars))))

/-- A context function that reads, with its results in the log (sec-getcontext, sec-hascontext). -/
def look (s : St) (l : Nat) (k : Lit) : St :=
  let h := s.x.has k.val
  let g := h.1.get k.val
  { s with x := g.1 }.emit (.got l k h.2 g.2)

/-- `getAllContexts()` with its result in the log (sec-getallcontexts). -/
def lookAll (s : St) (l : Nat) : St :=
  let r := s.x.all
  { s with x := r.1 }.emit (.all l r.2)

/-- The error of `mount`, `hydrate` and `unmount` during server rendering (component.mount.server). -/
def unavailable : String := "lifecycle_function_unavailable"

/-- A callback on the server: code without calls of `render`. -/
def callback : Code → St → Res
  | .seq a b, s | .wrap a b, s => (callback a s).andThen (callback b)
  | .say l e, s => (none, s.emit (.say l (e.eval s.vars)))
  | .get l k, s => (none, look s l k)
  | .all l, s => (none, lookAll s l)
  | .api l _ tried _ _ _, s => Res.attempt (some unavailable, s) l tried
  | _, s => (none, s)

/-- The callbacks at the end of a render (sec-rendercomponent steps 9 and 10): all of them, each once, in
    order, with the first exception. -/
def calls : Nd → St → Res
  | .seq a b, s =>
    let r := calls a s
    let r' := calls b r.2
    (r.1.or r'.1, r'.2)
  | .job j _, s => callback j.fn (s.emit (.called j.h j.l))
  | _, s => (none, s)

/-- The end of `render` (sec-rendercomponent steps 8 to 14): the callbacks run after the component context has
    been restored; then the call throws the exception of the content or else of a callback, or returns the
    HTML. -/
def rendered (l : Nat) (s : St) (r : Res) : Res :=
  let c := calls (.seq r.2.cbs r.2.own) (closeT l s r.2)
  match r.1.or c.1 with
  | some e => (some e, c.2)
  | none => (none, c.2.emit (.html l (r.2.out.html c.2.vars)))

/-- The state in which the script of an instance starts (sec-instantiatecomponent steps 1-3). -/
def openI (s : St) : St := { s with x := enter s.x s.x.cur none, own := .nil, out := .nil }

/-- The end of an instance (sec-instantiatecomponent steps 5 and 6): its effects come after those of its
    template, and its callbacks after those of its descendants. -/
def closeI (s t : St) (exp : Option Ex) : St :=
  { t with x := { t.x with cur := s.x.cur }, own := s.own, cbs := .seq t.cbs t.own
           out := .seq s.out (.seq t.out t.own), ret := exp }

/-! ## Execution -/

/-- The execution of code on the server (`srv`) or on the client, with the props object `p` of the instance:
    `p` is the expression of the prop, closed. A nested call takes the value of the expression, and a
    component element passes the expression.
    * On the server, `onMount` and `$effect` do nothing (sec-onmount, sec-effects-runtime-server), and
      `mount`, `hydrate` and `unmount` throw. On the client, `render` is not modelled: a component that is
      compiled for the client cannot be rendered to a String.
    * `unmount` on the client is only an event (`Event.unmount`); as code it is applied to an object that is no
      root, and does nothing (sec-unmount step 1).
    * What a call of undefined or null does is implementation-defined; here nothing. -/
def run (srv : Bool) : Code → Ex → St → Res
  | .skip, _, s => (none, s)
  | .seq a b, p, s => (run srv a p s).andThen (run srv b p)
  | .say l e, p, s => (none, s.emit (.say l ((e.subst p).eval s.vars)))
  | .get l k, _, s => (none, look s l k)
  | .all l, _, s => (none, lookAll s l)
  | .set k v, _, s => (none, { s with x := (s.x.set k.val v.val).1 })
  | .api l f tried c e opt, p, s =>
    if srv then Res.attempt (some unavailable, s) l tried
    else match f with
      | .unmount => (none, s)
      | _ => mounted l s (run srv c (.lit ((e.subst p).eval s.vars)) (openT s s.x.cur opt))
  | .render l tried c e opt, p, s =>
    if srv then Res.attempt (rendered l s (run srv c (.lit ((e.subst p).eval s.vars)) (openT s none opt))) l tried
    else (none, s)
  | .reg h l fn, p, s =>
    if srv && h != .onDestroy then (none, s)
    else (none, { s with own := .seq s.own (.job ⟨h, l, s.x.cur, fn.close p, false⟩ .nil) })
  | .text n, _, s => (none, s.push (.text n))
  | .live e, p, s => (none, s.push (.live (e.subst p)))
  | .el k, p, s =>
    let r := run srv k p { s with out := .nil }
    (r.1, { r.2 with out := .seq s.out (.el r.2.out) })
  | .elem ref c e, p, s =>
    let r := run srv c (e.subst p) { s with out := .nil, ret := none }
    (r.1, { r.2 with out := .seq s.out (.comp ref r.2.ret r.2.out), ret := s.ret })
  | .dyn l i cs e, p, s =>
    let n := s.counts i
    let t := { s with counts := fun j => if j = i then n + 1 else s.counts j }.emit (.pick l)
    if (cs n).nullish then (none, t.push (.slot l .nil))
    else
      let r := run srv (cs n) (e.subst p) { t with out := .nil }
      (r.1, { r.2 with out := .seq s.out (.slot l r.2.out), ret := s.ret })
  | .comp script body exp, p, s =>
    let r := (run srv script p (openI s)).andThen (run srv body p)
    (r.1, closeI s r.2 (exp.map (·.subst p)))
  | .wrap w c, p, s => (run srv w p s).andThen (run srv c p)
  | .undef, _, s => (none, s)
  | .null, _, s => (none, s)

/-! ## The life of the trees on the client -/

/-- The state variables that a callback reads outside of the trees that it mounts (sec-updatereaction). -/
def Code.deps : Code → List Nat
  | .seq a b | .wrap a b => a.deps ++ b.deps
  | .say _ e => e.vars
  | .api _ .unmount _ _ _ _ => []
  | .api _ _ _ _ e _ => e.vars
  | _ => []

/-- Whether a flush runs the effect when the variables `d` have changed: an effect that has not run, and a
    `$effect` that has read one of them (sec-flush); `onMount` is untracked (sec-onmount step 4.a). -/
def Job.due (d : List Nat) (j : Job) : Bool :=
  !j.ran || (j.h == .effect && j.fn.deps.any d.contains)

/-- A run of an effect: its component context is current (context.in-reaction), and `out` has then the trees
    that it has mounted. -/
def Job.start (j : Job) (s : St) : St :=
  let t := (run false j.fn (.lit 0)
    (St.emit { s with x := { s.x with cur := j.ctx }, out := .nil, own := .nil } (.called j.h j.l))).2
  { t with x := { t.x with cur := s.x.cur } }

/-- One round of a flush: the due effects run in the order of the effect tree (sec-flush). The effect of
    `onDestroy` runs without a call: it only returns the callback (sec-ondestroy step 3). -/
def visit (d : List Nat) : Nd → St → Nd × St
  | .seq a b, s =>
    let r := visit d a s
    let r' := visit d b r.2
    (.seq r.1 r'.1, r'.2)
  | .el k, s => let r := visit d k s; (.el r.1, r.2)
  | .comp ref ret k, s => let r := visit d k s; (.comp ref ret r.1, r.2)
  | .slot l k, s => let r := visit d k s; (.slot l r.1, r.2)
  | .tree l c ret k, s => let r := visit d k s; (.tree l c ret r.1, r.2)
  | .job j ts, s =>
    if j.due d && j.h != .onDestroy then
      let t := j.start s
      let r := visit d ts t
      (.job { j with ran := true } (.seq r.1 t.out), r.2)
    else
      let r := visit d ts s
      (.job { j with ran := true } r.1, r.2)
  | n, s => (n, s)

/-- Whether an effect has not run. -/
def Nd.fresh : Nd → Bool
  | .seq a b => a.fresh || b.fresh
  | .el k | .comp _ _ k | .slot _ k | .tree _ _ _ k => k.fresh
  | .job j ts => !j.ran || ts.fresh
  | _ => false

/-- The rounds of a flush, at most `n` more after the first: effects of trees that effects mount run in the
    next round (effect.order.rounds). -/
def rounds : Nat → List Nat → Nd → St → Nd × St
  | 0, d, k, s => visit d k s
  | n + 1, d, k, s =>
    let r := visit d k s
    if r.1.fresh then rounds n [] r.1 r.2 else r

/-- The destruction of a tree (sec-destroyeffect): the `onDestroy` callbacks whose effect has run are called,
    those of descendants first. The trees that its code has mounted stay. -/
def down : Nd → St → St
  | .seq a b, s => down b (down a s)
  | .el k, s | .comp _ _ k, s | .slot _ k, s => down k s
  | .job j _, s =>
    if j.ran && j.h == .onDestroy then (run false j.fn (.lit 0) (s.emit (.called j.h j.l))).2 else s
  | _, s => s

/-- The trees that the code of a destroyed tree has mounted. -/
def Nd.trees : Nd → Nd
  | .seq a b => .seq a.trees b.trees
  | .el k | .comp _ _ k | .slot _ k => k.trees
  | .tree l c ret k => .tree l c ret k
  | .job _ ts => ts.trees
  | _ => .nil

/-- The page: the mounted trees, and the state variables changed since the last flush. -/
structure Page where
  ts : Nd
  pend : List Nat := []
  s : St

/-- What happens to the page after the first call: a flush, an assignment of a state variable by an event
    handler, or `unmount` of all trees that code outside of a component has mounted. -/
inductive Event where
  | flush
  | write (i n : Nat)
  | unmount

/-- The roots that `unmount` destroys: their content without the trees that it has mounted. -/
def downRoots : Nd → St → St
  | .seq a b, s => downRoots b (downRoots a s)
  | .tree _ _ _ k, s => down k s
  | n, s => down n s

/-- What is left of them. -/
def leftRoots : Nd → Nd
  | .seq a b => .seq (leftRoots a) (leftRoots b)
  | .tree _ _ _ k => k.trees
  | n => n.trees

/-- One event. No component context is current in an event handler (sec-currentcomponentcontext). `fuel` bounds
    the rounds of a flush. -/
def step (fuel : Nat) (g : Page) (ev : Event) : Page :=
  let s := { g.s with x := { g.s.x with cur := none } }
  match ev with
  | .flush => let r := rounds fuel g.pend g.ts s; { ts := r.1, pend := [], s := r.2 }
  | .write i n =>
    if s.vars i = n then { g with s := s }
    else { g with pend := g.pend ++ [i], s := { s with vars := fun j => if j = i then n else s.vars j } }
  | .unmount =>
    let t := downRoots g.ts { s with out := .nil, own := .nil }
    { ts := .seq (leftRoots g.ts) t.out, pend := g.pend, s := { t with out := .nil } }

/-- The events one after the other. -/
def play (fuel : Nat) (g : Page) (evs : List Event) : Page := evs.foldl (step fuel) g

/-! ## What can be observed -/

/-- The targets of the mounted trees: the label of the call and the HTML. -/
def Nd.targets (vs : Nat → Nat) : Nd → List (Nat × String)
  | .seq a b => a.targets vs ++ b.targets vs
  | .el k | .comp _ _ k | .slot _ k => k.targets vs
  | .tree l _ _ k => (l, k.html vs) :: k.targets vs
  | .job _ ts => ts.targets vs
  | _ => []

/-- The values that `bind:this` holds: the label and what the exported function returns. -/
def Nd.refs (vs : Nat → Nat) : Nd → List (Nat × Option Nat)
  | .seq a b => a.refs vs ++ b.refs vs
  | .el k | .slot _ k | .tree _ _ _ k => k.refs vs
  | .comp ref ret k => (ref.toList.map fun l => (l, ret.map (·.eval vs))) ++ k.refs vs
  | .job _ ts => ts.refs vs
  | _ => []

/-- What code outside can see of a page: the log, the HTML in the targets, the bound instances, the state. -/
structure Obs where
  log : List Ev
  targets : List (Nat × String)
  refs : List (Nat × Option Nat)

/-- The observation of a page. -/
def Page.obs (g : Page) : Obs := ⟨g.s.log, g.ts.targets g.s.vars, g.ts.refs g.s.vars⟩

/-- The state without the log and the output of the code around a call. -/
def St.alone (s : St) : St := { s with own := .nil, cbs := .nil, out := .nil, log := [], ret := none }

/-- The page after `c` has run on the client in the state `s` with the prop `p`: a call of `mount` or `hydrate`
    (`Code.api`), or of a component in the component context that is current in `s`. -/
def pageOf (c : Code) (p : Ex) (s : St) : Page :=
  let r := run false c p s.alone
  { ts := .seq r.2.out r.2.own, s := { r.2 with out := .nil, own := .nil } }

/-- The observations after the call and after each of the events. -/
def life (fuel : Nat) (c : Code) (p : Ex) (s : St) (evs : List Event) : Obs := (play fuel (pageOf c p s) evs).obs

/-- What `render(c, { props, context })` in the state `s` gives: how it ends, and the log with the HTML. -/
def renderOf (l : Nat) (c : Code) (e : Ex) (opt : Option (List (Lit × Lit))) (s : St) : Option String × List Ev :=
  let r := run true (.render l false c e opt) (.lit 0) s.alone
  (r.1, r.2.log)

end SvelteSSR.Pkg15Components11
