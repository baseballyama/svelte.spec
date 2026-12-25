/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the evaluation of the modules of a program and
  of the instances of its components on the reactivity machine of Annex D.1
  (sec-component-structure-runtime, sec-svelte-modules-runtime, sec-component-interface).

  * `World`: the state of the machine, the modules evaluated, the number of instances, the last output
    of each effect, and the trace: the start of every top-level statement and every output, in order.
  * `evalModule`: the evaluation of a module by the host (ECMA-262, InnerModuleEvaluation): the modules
    that it requests first, then its statements, unless it has been evaluated. `loadModule`: the same, and
    the effects that the scripts create.
  * `instantiate`: the creation of an instance (sec-instantiatecomponent): the statements of the
    instance script, then the effects of the template. On the server the template is output once.
  * `perform`: what happens after the start: a statement of a script, of an exported function or of an
    event handler, `mount` or `hydrate` of a component (`bind:this` of a component element gives the
    same object), `render`, `flushSync()`, and a dynamic import.

  Writes of a script and of an event handler are Sets outside any reaction (sec-set,
  sec-reactivity-agent-state); the effects of the machine run in the flush that follows the creation of
  the instance.
-/
import SvelteRender.Pkg01SourceText05

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event trueVal)
open SvelteRender.Pkg15Components03 (RP)

/-- What happens, in order: the statement `k` of the script of a scope starts to be evaluated; a script
    or a function outputs a value; effect `e` outputs a value (the text of a template that it renders,
    or the output of an `$effect`). On the server `render e` is the output of the template. -/
inductive Tr where
  | item (s : Scope) (k : Nat)
  | log (v : Val)
  | out (e : Nat) (v : Val)
deriving DecidableEq, Repr

/-- The state of a run: the machine of Annex D.1 (`st`), the number of the next property source and
    object, the modules evaluated so far (the module map of the host), the number of instances, the last
    output of each effect, and the trace. -/
structure World where
  st : St Val
  next : Nat := 0
  evald : List Nat := []
  cnt : Nat := 0
  shown : Nat → Option Val := fun _ => none
  tr : List Tr := []

/-- Perform a program outside any reaction: each read of a signal is Get (sec-get). -/
def getAll (g : Graph Val) : RP Val Val → St Val → St Val × Val
  | .pure v, st => (st, v)
  | .read s k, st =>
    let r := SvelteReactivity.get g st.src s st.ds
    getAll g (k r.2) { st with ds := r.1 }
  | .plain i k, st => getAll g (k (st.src.val i)) st

section
variable (R : Run)

/-- The value of a program in the current state, read outside any reaction. -/
def World.eval (p : RP Val Val) (w : World) : World × Val :=
  let r := getAll R.graph p w.st
  ({ w with st := r.1 }, r.2)

/-- Set of a source outside any reaction (sec-set). -/
def World.put (c : Nat) (v : Val) (w : World) : World :=
  { w with st := SvelteReactivity.set R.graph w.st c v }

/-- An event of the trace. -/
def World.emit (t : Tr) (w : World) : World := { w with tr := w.tr ++ [t] }

/-- A number that no object and no property source has. -/
def World.alloc (w : World) : World × Nat := ({ w with next := w.next + 1 }, w.next)

mutual
/-- CreateStateProxy (sec-createstateproxy): an ordinary object becomes a state proxy, whose properties
    have sources that hold the proxied values; any other value stays as it is. The source of a property
    is created with the proxy, not at its first use. -/
def proxify : Val → World → World × Val
  | .obj _ ps, w =>
    let r := proxifyProps ps w
    let a := r.1.alloc
    (a.1, .prx a.2 r.2)
  | v, w => (w, v)
/-- The sources of the properties of a state proxy, in order. -/
def proxifyProps : List (String × Val) → World → World × List (String × Nat)
  | [], w => (w, [])
  | (k, v) :: ps, w =>
    let r := proxify v w
    let a := r.1.alloc
    let r' := proxifyProps ps (a.1.put R (propCell a.2) r.2)
    (r'.1, (k, a.2) :: r'.2)
end

mutual
/-- The value of what is assigned: an object literal creates a new object. -/
def build (s : Scope) (loc : List (String × Val)) : Init → World → World × Val
  | .e x, w => w.eval R (R.evalE s loc x)
  | .obj ps, w =>
    let r := buildProps s loc ps w
    let a := r.1.alloc
    (a.1, .obj a.2 r.2)
/-- The properties of an object literal, in order. -/
def buildProps (s : Scope) (loc : List (String × Val)) : List (String × Init) → World → World × List (String × Val)
  | [], w => (w, [])
  | (k, x) :: ps, w =>
    let r := build s loc x w
    let r' := buildProps s loc ps r.1
    (r'.1, (k, r.2) :: r'.2)
end

/-- The value that a variable with this rune holds when `v` is assigned to it (sec-state-variables):
    `$state` makes an ordinary object a state proxy, `$state.raw` does not. -/
def store (r : Rune) (v : Val) (w : World) : World × Val := match r with
  | .state => proxify R v w
  | _ => (w, v)

/-- The assignment `x = v` to the binding `b` (sec-state-variables). An assignment to a constant, a
    function, a derived or an import is no part of the model: it does nothing. -/
def assign (b : Option Bnd) (v : Val) (w : World) : World := match b with
  | some (.var s x) => match locate x (R.items s) 0 with
    | some (k, .var false r) => if r = .derived then w else
      let p := store R r v w
      p.1.put R (R.cell s k) p.2
    | _ => w
  | _ => w

/-- The binding is created by `$state` or `$state.raw`. -/
def isState (b : Bnd) : Bool := match b with
  | .var s x => match locate x (R.items s) 0 with
    | some (_, .var _ .state) | some (_, .var _ .raw) => true
    | _ => false
  | _ => false

/-- The state behind the binding is set to `v` (sec-state-variables), also if it is declared with `const`,
    which forbids only assignments in the script. -/
def setState (b : Bnd) (v : Val) (w : World) : World := match b with
  | .var s x => match locate x (R.items s) 0 with
    | some (k, .var _ r) =>
      let p := store R r v w
      p.1.put R (R.cell s k) p.2
    | _ => w
  | _ => w

/-- The setter behind the property `n` of the instance exports object of instance `i`
    (source.interface.instance-export-assign-state): it sets the state that the local name of the export
    specifier declares; for a `let` variable this is the assignment in the instance script
    (`setState_assign`). For any other property, also that of an imported state, the effect of an
    assignment is implementation-defined (sec-annex-e-source-text-list); here it does nothing. -/
def setExport (i : Nat) (n : String) (v : Val) (w : World) : World :=
  match (instanceExports R.p (R.modOf i)).lookup n with
  | some (l, true) => match R.ownBnd i l with
    | some b => if isState R b then setState R b v w else w
    | none => w
  | _ => w

/-- The assignment `o.k = v` (sec-stateproxyset for a state proxy with the property `k`). An assignment
    to a property that a state proxy does not have, or to any other object, is no part of the model. -/
def setMember (o : Val) (k : String) (v : Val) (w : World) : World := match o with
  | .prx _ ps => match ps.lookup k with
    | some c =>
      let p := proxify R v w
      p.1.put R (propCell c) p.2
    | none => w
  | .exp i => setExport R i k v w
  | _ => w

/-- One statement of a function body, in the scope of the function. -/
def runAct (s : Scope) (loc : List (String × Val)) : Act → World → World
  | .log e, w => let r := w.eval R (R.evalE s loc e); r.1.emit (.log r.2)
  | .set x v, w =>
    let r := build R s loc v w
    assign R (R.bnd s x) r.2 r.1
  | .setMem o k v, w =>
    let r := w.eval R (R.evalE s loc o)
    let q := build R s loc v r.1
    setMember R r.2 k q.2 q.1

/-- A function declaration of a script: its parameters, body and result. -/
def funcAt (its : List Item) (f : String) : Option (List String × List Act × Expr) :=
  its.findSome? (fun it => match it with
    | .func g ps body ret _ => if g = f then some (ps, body, ret) else none
    | _ => none)

/-- The call of the function `f` declared in the scope `s` with the arguments `args`
    (source.interface.instance-export-functions): its body runs in that scope. -/
def callFn (s : Scope) (f : String) (args : List Val) (w : World) : World × Val :=
  match funcAt (R.items s) f with
  | some (ps, body, ret) =>
    let loc := ps.zip (args ++ List.replicate ps.length .undef)
    (body.foldl (fun w a => runAct R s loc a w) w).eval R (R.evalE s loc ret)
  | none => (w, .undef)

/-- The arguments of a call, in order. -/
def buildArgs (s : Scope) : List Init → World → World × List Val
  | [], w => (w, [])
  | x :: xs, w =>
    let r := build R s [] x w
    let r' := buildArgs s xs r.1
    (r'.1, r.2 :: r'.2)

/-- One statement of a script or of an event handler of the scope `s`. -/
def runStmt (s : Scope) : Stmt → World → World
  | .act a, w => runAct R s [] a w
  | .call dst f args, w =>
    let r := w.eval R (R.evalE s [] f)
    let q := buildArgs R s args r.1
    match r.2 with
    | .fn s' f' =>
      let c := callFn R s' f' q.2 q.1
      match dst with
      | some x => assign R (R.bnd s x) c.2 c.1
      | none => c.1
    | _ => q.1

/-- The evaluation of the statement `it` at position `k` of the script of `s`. A variable gets its
    initial value; a derived is evaluated when it is read; the effects of a script are created with its
    instance (`instantiate`) or after the evaluation of the modules (`loadModule`); a function declaration, an import and an export evaluate nothing. -/
def runItem (s : Scope) (k : Nat) (it : Item) (w : World) : World :=
  let w := w.emit (.item s k)
  match it with
  | .decl _ r _ v _ => if r = .derived then w else
    let b := build R s [] v w
    let p := store R r b.2 b.1
    p.1.put R (R.cell s k) p.2
  | .exportDefault v => let b := build R s [] v w; b.1.put R (R.cell s k) b.2
  | .stmt x => runStmt R s x w
  | _ => w

/-- The statements `its` of the script of `s`, the first of which has position `k`, in source order. -/
def runItems (s : Scope) : Nat → List Item → World → World
  | _, [], w => w
  | k, it :: its, w => runItems s (k + 1) its (runItem R s k it w)

/-- The evaluation of module `m` by the host (ECMA-262, 16.2.1.6.1.3 InnerModuleEvaluation): a module
    that has been evaluated, or whose evaluation has started, is not evaluated again
    (source.module.evaluation, source.module-script.once). -/
def evalModule : Nat → Nat → World → World
  | 0, _, w => w
  | n + 1, m, w => if m ∈ w.evald then w else
    let w1 := ((R.p.allItems m).filterMap Item.request).foldl (fun w m' => evalModule n m' w)
      { w with evald := m :: w.evald }
    runItems R (.mod m) 0 (R.p.items m) w1

/-- The bound on the nesting of module evaluations: each starts the evaluation of another module. -/
def Program.fuel (P : Program) : Nat := P.mods.length + 1

/-- The modules that became evaluated from `w` to `w'`. -/
def newMods (P : Program) (w w' : World) : List Nat :=
  (List.range P.mods.length).filter (fun m => decide (m ∈ w'.evald ∧ m ∉ w.evald))

/-- The numbers of the effects of the scripts of the modules `l`. -/
def Run.modEffNos (R : Run) (l : List Nat) : List Nat :=
  l.flatMap (fun m => (List.range (R.effects (R.insts.length + m)).length).map
    (fun j => (R.insts.length + m) * R.p.span + j))

/-- The host evaluates module `m` (source.module.evaluation). The effects that the scripts create in
    effect roots (sec-effect-root) run in the next flush, so they are created here after the evaluation;
    the order of those of different modules is no part of the model. On the server `$effect.root` does
    nothing. -/
def loadModule (m : Nat) (w : World) : World :=
  let w1 := evalModule R R.p.fuel m w
  if R.p.server then w1 else
    let st' := (R.modEffNos (newMods R.p w w1)).foldl
      (fun st e => SvelteReactivity.createTop R.graph e st) w1.st
    { w1 with st := st' }

/-- The creation of an instance of the component of module `c` (sec-instantiatecomponent,
    source.interface.default-export, source.instance-script.per-instance). On the client the effects
    of the template and of the script are created after the script; on the server each expression of
    the template is output once, and no effect is created. -/
def instantiate (c : Nat) (w : World) : World :=
  let i := w.cnt
  let w1 := runItems R (.inst i) 0 (R.p.instItems c) { w with cnt := i + 1 }
  if R.p.server then
    (List.range (match R.p.comp c with | some C => C.texts.length | none => 0)).foldl (fun w j =>
      let r := w.eval R (R.prog (i * R.p.span + j)); r.1.emit (.out (i * R.p.span + j) r.2)) w1
  else
    let st' := (List.range (R.effects i).length).foldl
      (fun st j => SvelteReactivity.createTop R.graph (i * R.p.span + j) st) w1.st
    { w1 with st := st' }

/-- Whether an instance of the component of `c` can be created: it is the next one of the run, and its
    module has a component. -/
def canCreate (c : Nat) (w : World) : Bool :=
  decide (R.insts[w.cnt]? = some c) && (R.p.comp c).isSome

/-- The round limit of a flush (batch.depth-limit). -/
def limit : Nat := 1000

/-- The effects that ran, in order, according to the events of the machine. -/
def runsOf (L : List Event) : List Nat :=
  L.filterMap (fun x => match x with | .run e _ => some e | _ => none)

/-- `flushSync()` (sec-flush): each effect that runs outputs the value of its expression. -/
def flush (w : World) : World := match SvelteReactivity.flush R.graph limit w.st with
  | .ok st' =>
    let v := fun e => (R.prog e).run (trueVal R.graph st'.src) st'.src.val
    let es := (runsOf (st'.ev.drop w.st.ev.length)).filter (fun e => !st'.dead e)
    { w with st := st', shown := fun e => if e ∈ es then some (v e) else w.shown e,
             tr := w.tr ++ es.map (fun e => .out e (v e)) }
  | .depthExceeded st' | .error st' => { w with st := st' }

/-- What happens after the start:
    * `stmt s x`: the statement `x` in the scope `s` (an event handler);
    * `mount s dst e hydrate`: `dst = mount(e, ...)` (or `hydrate`) and `flushSync()`, before and after
      the assignment (sec-mount, sec-api-hydrate);
    * `render s e`: `render(e)` of `svelte/server` (sec-ssr);
    * `flush`: `flushSync()`;
    * `load m`: a dynamic import of module `m`. -/
inductive Op where
  | stmt (s : Scope) (x : Stmt)
  | mount (s : Scope) (dst : String) (e : Expr) (hydrate : Bool)
  | render (s : Scope) (e : Expr)
  | flush
  | load (m : Nat)
deriving Repr, Inhabited

/-- Perform one operation. `mount` and `hydrate` differ in the nodes that they create or use
    (sec-hydration), which is no part of this model. -/
def perform (w : World) : Op → World
  | .stmt s x => runStmt R s x w
  | .mount s dst e _ =>
    let r := w.eval R (R.evalE s [] e)
    match r.2 with
    | .comp c => if !R.p.server && canCreate R c r.1 then
        let i := r.1.cnt
        flush R (assign R (R.bnd s dst) (.exp i) (flush R (instantiate R c r.1)))
      else r.1
    | _ => r.1
  | .render s e =>
    let r := w.eval R (R.evalE s [] e)
    match r.2 with
    | .comp c => if R.p.server && canCreate R c r.1 then instantiate R c r.1 else r.1
    | _ => r.1
  | .flush => flush R w
  | .load m => loadModule R m w

/-- The state before anything is evaluated: no variable has a value and no effect exists. -/
def boot : World :=
  { st := (List.range R.graph.nEff).foldl (fun st e => SvelteReactivity.destroyTop R.graph e st)
      (SvelteReactivity.init R.graph (fun _ => .undef)) }

/-- The start of a program: the host evaluates the module `h`. -/
def start (h : Nat) : World := loadModule R h (boot R)

/-- A run of a program: the start, then the operations in order. -/
def runOps (h : Nat) (ops : List Op) : World := ops.foldl (perform R) (start R h)

end

end SvelteRender.Pkg01SourceText05
